module
public import HalfAdder.Circuit
import Mathlib.Tactic

/-! A Toffoli with seven CNOTs and seven one-qubit gates.
Each mix contributes a factor of 1/√2, divided out at the end. -/

@[expose] public section
noncomputable section
namespace HalfAdder.Seven
open HalfAdder.Circuit

/-- Amplitudes indexed by the two controls and then the target. -/
abbrev State := Bool → Bool → Bool → ℂ

def cba (f : State) : State := fun a b c => f (a ^^ b) b c
def cbc (f : State) : State := fun a b c => f a b (c ^^ b)
def cca (f : State) : State := fun a b c => f (a ^^ c) b c
def cab (f : State) : State := fun a b c => f a (b ^^ a) c
def ccb (f : State) : State := fun a b c => f a (b ^^ c) c
def cac (f : State) : State := fun a b c => f a b (c ^^ a)

def onA (u : Ket → Ket) (f : State) : State := fun a b c => u (fun t => f t b c) a
def onB (u : Ket → Ket) (f : State) : State := fun a b c => u (fun t => f a t c) b
def onC (u : Ket → Ket) (f : State) : State := fun a b c => u (fun t => f a b t) c

/-- Product in time order. Each call to onA, onB, or onC counts as one gate. -/
def numerator (z : ℂ) (input : State) : State :=
  let f := cba input
  let f := onC (single z ∘ mix) f
  let f := onA (single z⁻¹) f
  let f := cbc f
  let f := cca f
  let f := onC (mix ∘ single z⁻¹) f
  let f := cab f
  let f := onB (mix ∘ single z) f
  let f := onA (mix ∘ single z⁻¹) f
  let f := cba f
  let f := ccb f
  let f := cac f
  let f := onB (single z ∘ mix) f
  onA (single z ∘ mix) f

def action (z : ℂ) (f : State) : State := fun a b c => numerator z f a b c / 8

set_option maxHeartbeats 2800000 in
theorem action_eq (z : ℂ) (hz : z^4 = -1) (f : State) (a b c : Bool) :
    action z f a b c = f a b (c ^^ (a && b)) := by
  have hi : z⁻¹ = -z^3 := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination -hz
  have h8 : z^8 = 1 := by rw [show (8:ℕ) = 4*2 from rfl,pow_mul,hz]; norm_num
  cases a <;> cases b <;> cases c <;>
    simp [action,numerator,cba,cbc,cca,cab,ccb,cac,onA,onB,onC,
      Function.comp_apply,mix,single,phase,hi] <;>
    ring_nf <;> simp only [hz,h8] <;> ring

/-- The usual complex eighth root gives Toffoli on every input state. -/
theorem toffoli (f : State) :
    action ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) f =
      fun a b c => f a b (c ^^ (a && b)) := by
  funext a b c
  exact action_eq _ primitive f a b c

/-- Reverse the gates, invert each one, exchange the two control names,
and omit the last CNOT. This realizes the reversible half-adder. -/
def adder (z : ℂ) (input : State) : State :=
  let f := onB (mix ∘ single z⁻¹) input
  let f := onA (mix ∘ single z⁻¹) f
  let f := cbc f
  let f := cca f
  let f := cab f
  let f := onB (single z ∘ mix) f
  let f := onA (single z⁻¹ ∘ mix) f
  let f := cba f
  let f := onC (single z ∘ mix) f
  let f := ccb f
  let f := cac f
  let f := onB (single z) f
  let f := onC (mix ∘ single z⁻¹) f
  fun a b c => f a b c / 8

set_option maxHeartbeats 2800000 in
theorem adder_eq (z : ℂ) (hz : z^4 = -1) (f : State) (a b c : Bool) :
    adder z f a (b ^^ a) (c ^^ (a && b)) = f a b c := by
  have hi : z⁻¹ = -z^3 := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination -hz
  have h8 : z^8 = 1 := by rw [show (8:ℕ) = 4*2 from rfl,pow_mul,hz]; norm_num
  have h12 : z^12 = -1 := by rw [show (12:ℕ) = 4*3 from rfl,pow_mul,hz]; norm_num
  cases a <;> cases b <;> cases c <;>
    simp [adder,cba,cbc,cca,cab,ccb,cac,onA,onB,onC,
      Function.comp_apply,mix,single,phase,hi] <;>
    ring_nf <;> simp only [h8,h12] <;> ring

end HalfAdder.Seven
