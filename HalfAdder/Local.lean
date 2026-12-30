module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! The action of two copies of a one-qubit gate on the real Bell basis. -/

@[expose] public section
noncomputable section
namespace HalfAdder

open scoped ComplexConjugate

/-- Row-major amplitudes 00, 01, 10, 11. -/
structure Pair where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ

/-- A special unitary two-by-two matrix has the indicated second row. -/
theorem second_row (a b c d : ℂ) (det : a*d-b*c=1)
    (norm : a*conj a + b*conj b=1) (cross : c*conj a+d*conj b=0) :
    c = -conj b ∧ d = conj a := by
  constructor
  · linear_combination a*cross - c*norm - conj b*det
  · linear_combination b*cross - d*norm + conj a*det

inductive Bell
  | unit | flip | sign | both
  deriving DecidableEq

namespace Bell

def vector : Bell → Pair
  | .unit => ⟨1,0,0,1⟩
  | .flip => ⟨0,1,1,0⟩
  | .sign => ⟨1,0,0,-1⟩
  | .both => ⟨0,1,-1,0⟩

/-- Coefficients in the unnormalized real Bell basis. -/
def read (v : Pair) : Bell → ℂ
  | .unit => (v.a + v.d)/2
  | .flip => (v.b + v.c)/2
  | .sign => (v.a - v.d)/2
  | .both => (v.b - v.c)/2

theorem read_vector (i j : Bell) :
    read (vector i) j = if i = j then 1 else 0 := by
  cases i <;> cases j <;> norm_num [read,vector]

/-- Action of U ⊗ U on the four amplitudes, for U with rows (a,b), (c,d). -/
def tensor (a b c d : ℂ) (v : Pair) : Pair :=
  ⟨a*a*v.a + a*b*v.b + b*a*v.c + b*b*v.d,
   a*c*v.a + a*d*v.b + b*c*v.c + b*d*v.d,
   c*a*v.a + c*b*v.b + d*a*v.c + d*b*v.d,
   c*c*v.a + c*d*v.b + d*c*v.c + d*d*v.d⟩

def coeff (a b : ℂ) (i j : Bell) :=
  read (tensor a b (-conj b) (conj a) (vector i)) j

def odd : Bell → Bool
  | .flip | .sign => true
  | _ => false

theorem fixed (a b : ℂ) (h : a*conj a + b*conj b=1) :
    coeff a b .both .both = 1 := by
  simp only [coeff,read,tensor,vector]
  linear_combination h

theorem allowed (a b : ℂ) (i j : Bell) (h : coeff a b i j ≠ 0) :
    i = .both ↔ j = .both := by
  cases i <;> cases j <;> simp
  all_goals
    apply h
    simp only [coeff,read,tensor,vector]
    ring

theorem same_phase (a b : ℂ) (i j : Bell) (h : i.odd = j.odd) :
    (coeff a b i j).im = 0 := by
  cases i <;> cases j <;> simp [odd] at h
  all_goals simp [coeff,read,tensor,vector,Complex.div_ofNat_im,Complex.mul_im]; ring

theorem change_phase (a b : ℂ) (i j : Bell) (h : i.odd ≠ j.odd) :
    (coeff a b i j).re = 0 := by
  cases i <;> cases j <;> simp [odd] at h
  all_goals simp [coeff,read,tensor,vector,Complex.div_ofNat_re,Complex.mul_re]; ring

end Bell

end HalfAdder
