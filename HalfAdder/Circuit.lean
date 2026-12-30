module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Exact verification of the thirteen-gate circuit, with wires ordered a, b, c. -/

@[expose] public section
noncomputable section
namespace HalfAdder.Circuit

abbrev Ket := Bool → ℂ

/-- Hadamard numerator. The two factors of 1/√2 are applied together at the end. -/
def mix (f : Ket) : Ket
  | false => f false + f true
  | true => f false - f true

def phase (z : ℂ) (x : Bool) := if x then z else 1
def single (z : ℂ) (f : Ket) (x : Bool) := phase z x * f x
def controlledX (a : Bool) (f : Ket) (x : Bool) := f (x ^^ a)

/-- Gates through the T of the combined T-then-H on c. -/
def central (z : ℂ) (a b : Bool) (f : Ket) : Ket :=
  let g := single z⁻¹ (controlledX b f)
  let h := single z (controlledX a g)
  let k := single z⁻¹ (controlledX b h)
  single z (controlledX a k)

/-- The last four gates map the control pair to a, b xor a with this phase. -/
def controls (z : ℂ) (a b : Bool) :=
  phase z a * phase z b * phase z⁻¹ (b ^^ a)

/-- Holding the two classical controls fixed, verify the central sign on c. -/
theorem phase_identity (z : ℂ) (hz : z^4 = -1) (a b : Bool) (f : Ket) (x : Bool) :
    controls z a b * central z a b f x =
      (if a && b && x then -1 else 1) * f x := by
  have hn : z ≠ 0 := by
    intro e
    simp [e] at hz
  cases a <;> cases b <;> cases x <;>
    simp [controls,central,single,phase,controlledX] <;>
    field_simp
  ring_nf
  simp [hz]

def action (z : ℂ) (a b : Bool) (f : Ket) (x : Bool) : ℂ :=
  controls z a b * mix (central z a b (mix f)) x / 2

theorem action_eq (z : ℂ) (hz : z^4 = -1) (a b : Bool) (f : Ket) (x : Bool) :
    action z a b f x = f (x ^^ (a && b)) := by
  unfold action
  cases x
  · rw [mix,mul_add,phase_identity z hz,phase_identity z hz]
    cases a <;> cases b <;> simp [mix]
    ring
  · rw [mix,mul_sub,phase_identity z hz,phase_identity z hz]
    cases a <;> cases b <;> simp [mix]
    ring

/-- The circuit is exact on every basis input, including the carry-one inputs. -/
theorem basis (z : ℂ) (hz : z^4 = -1) (a b c : Bool) :
    (a, b ^^ a, action z a b (fun y => if y = c then 1 else 0)) =
      (a, b ^^ a, (fun x => if x = (c ^^ (a && b)) then 1 else 0 : Ket)) := by
  congr 1
  congr 1
  funext x
  rw [action_eq z hz]
  cases a <;> cases b <;> cases c <;> cases x <;> rfl

theorem primitive : ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) ^ 4 = -1 := by
  have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have k : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
    linear_combination Complex.I_sq
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul,div_pow,h,k]
  convert Complex.I_sq using 2
  ring

end HalfAdder.Circuit
