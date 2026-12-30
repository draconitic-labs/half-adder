module
public import HalfAdder.Circuit
public import HalfAdder.Local
public import HalfAdder.Support

/-! The local complex amplitudes implement the two possible transitions. -/

@[expose] public section
noncomputable section
namespace HalfAdder

def bellRule (a b : ℂ) : Rule Bell where
  value := Bell.coeff a b
  keep i j := (i = .both ↔ j = .both) ∧ i.odd = j.odd
  toggle i j := (i = .both ↔ j = .both) ∧ i.odd ≠ j.odd
  real_ok i j h := by
    have hn : Bell.coeff a b i j ≠ 0 := fun e => h (by rw [e]; rfl)
    exact ⟨Bell.allowed a b i j hn, by_contra fun e => h (Bell.change_phase a b i j e)⟩
  imag_ok i j h := by
    have hn : Bell.coeff a b i j ≠ 0 := fun e => h (by rw [e]; rfl)
    exact ⟨Bell.allowed a b i j hn, fun e => h (Bell.same_phase a b i j e)⟩

end HalfAdder
