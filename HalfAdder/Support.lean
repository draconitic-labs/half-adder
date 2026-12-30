module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Two real support sets for a complex linear circuit
A True tag denotes the imaginary part and a False tag denotes the real part.
-/

@[expose] public section
noncomputable section
namespace HalfAdder

variable {ι : Type*} [Fintype ι]

def component (t : Bool) (z : ℂ) : ℝ := if t then z.im else z.re

/-- Each real contribution keeps the tag. Each imaginary contribution toggles it. -/
structure Rule (ι : Type*) where
  value : ι → ι → ℂ
  keep : ι → ι → Prop
  toggle : ι → ι → Prop
  real_ok : ∀ i j, (value i j).re ≠ 0 → keep i j
  imag_ok : ∀ i j, (value i j).im ≠ 0 → toggle i j

namespace Rule

def applyTo (g : Rule ι) (v : ι → ℂ) (j : ι) : ℂ :=
  ∑ i, v i * g.value i j

def next (g : Rule ι) (S : ι → Bool → Prop) (j : ι) (t : Bool) : Prop :=
  ∃ i, (S i t ∧ g.keep i j) ∨ (S i (!t) ∧ g.toggle i j)

theorem step (g : Rule ι) (v : ι → ℂ) (S : ι → Bool → Prop)
    (h : ∀ i t, component t (v i) ≠ 0 → S i t)
    (j : ι) (t : Bool) (hne : component t (g.applyTo v j) ≠ 0) :
    g.next S j t := by
  by_contra bad
  apply hne
  have term (i : ι) : component t (v i * g.value i j) = 0 := by
    have a : component t (v i) * (g.value i j).re = 0 := by
      by_contra e
      obtain ⟨l,r⟩ := mul_ne_zero_iff.mp e
      exact bad ⟨i, Or.inl ⟨h i t l, g.real_ok i j r⟩⟩
    have b : component (!t) (v i) * (g.value i j).im = 0 := by
      by_contra e
      obtain ⟨l,r⟩ := mul_ne_zero_iff.mp e
      exact bad ⟨i, Or.inr ⟨h i (!t) l, g.imag_ok i j r⟩⟩
    cases t <;> simp [component,Complex.mul_re,Complex.mul_im] at a b ⊢
    · rw [mul_eq_zero.mpr a,mul_eq_zero.mpr b,sub_zero]
    · rw [mul_eq_zero.mpr a,mul_eq_zero.mpr b,add_zero]
  cases t
  · simp only [component, Bool.false_eq_true, ↓reduceIte, applyTo,Complex.re_sum]
    exact Finset.sum_eq_zero fun i _ => term i
  · simp only [component, ↓reduceIte, applyTo, Complex.im_sum]
    exact Finset.sum_eq_zero fun i _ => term i

def run (v : ι → ℂ) : List (Rule ι) → (ι → ℂ)
  | [] => v
  | g :: gs => run (g.applyTo v) gs

def reach (S : ι → Bool → Prop) : List (Rule ι) → (ι → Bool → Prop)
  | [] => S
  | g :: gs => reach (g.next S) gs

theorem path (v : ι → ℂ) (S : ι → Bool → Prop)
    (h : ∀ i t, component t (v i) ≠ 0 → S i t)
    (gs : List (Rule ι)) (j : ι) (t : Bool)
    (hne : component t (run v gs j) ≠ 0) :
    reach S gs j t := by
  induction gs generalizing v S with
  | nil => exact h j t hne
  | cons g gs ih => exact ih (g.applyTo v) (g.next S) (g.step v S h) hne

/-- Squaring an eighth root of minus one yields two nonzero components. -/
theorem phase (u : ℂ) (hu : u^8 = -1) (t : Bool) :
    component t (u^2) ≠ 0 := by
  intro h
  have z : ((u^2)^2).im = 0 := by
    rw [sq,Complex.mul_im]
    cases t <;> simp [component] at h <;> simp [h]
  have e : (((u^2)^2)^2).re = -1 := by
    rw [← pow_mul,← pow_mul]
    norm_num [hu]
  rw [sq,Complex.mul_re,z] at e
  nlinarith [sq_nonneg (((u^2)^2).re)]

/-- If a real target coefficient is nonzero and the eighth power of the
global phase is -1, both tags must arrive at that output. -/
theorem required [DecidableEq ι] (gs : List (Rule ι)) (i j : ι)
    (u : ℂ) (hu : u^8 = -1) (a : ℝ) (ha : a ≠ 0)
    (he : run (fun k => if k = i then 1 else 0) gs j = u^2 * a) :
    ∀ t, reach (fun k b => k = i ∧ b = false) gs j t := by
  intro t
  refine path (fun k => if k = i then 1 else 0) _ ?_ gs j t ?_
  · intro k b hb
    by_cases e : k = i <;> cases b <;> simp [component,e] at hb ⊢
  · rw [he]
    have h := mul_ne_zero (phase u hu t) ha
    cases t <;> simpa [component,Complex.mul_re,Complex.mul_im] using h

end Rule
end HalfAdder
