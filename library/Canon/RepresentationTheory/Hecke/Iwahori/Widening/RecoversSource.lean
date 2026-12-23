import Canon.RepresentationTheory.Hecke.Iwahori.Sanity

noncomputable section
open LaurentPolynomial
namespace CoxeterSystem.IwahoriSanity
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
variable {R : Type*} [CommRing R] (p : M.HeckeParameters R)

/-- The printed parameters: a datum `d` over `ℤ[q^{1/2}, q^{-1/2}]` is
`generic` exactly when its coefficients are the printed `a_s = q − 1`, `b_s = q` for every `s`
(`q = T 2`); the field `conj`, a proposition, adds no datum beside the printed pair.
See more: de Cataldo–Migliorini, *The decomposition theorem …*, §4.4, unnumbered, p. 67.
Catalogue: rt-def-hecke-algebra. -/
theorem heckeParameters_eq_generic_iff (d : M.HeckeParameters ℤ[T;T⁻¹]) :
    d = .generic M ↔ d.a = (fun _ ↦ T 2 - 1) ∧ d.b = (fun _ ↦ T 2) := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨ha, hb⟩
    obtain ⟨a, b, c⟩ := d
    dsimp only at ha hb
    subst ha hb
    rfl

omit [CommRing R] in
/-- On the print's regime, one parameter pair for all `s`, the field `conj` refuses nothing: every
constant pair `a_s = α`, `b_s = β` over any commutative ring is a parameter datum.
See more: de Cataldo–Migliorini, *The decomposition theorem …*, §4.4, unnumbered, p. 67.
Catalogue: rt-def-hecke-algebra. -/
theorem heckeParameters_exists_const (α β : R) :
    ∃ d : M.HeckeParameters R, d.a = (fun _ ↦ α) ∧ d.b = (fun _ ↦ β) :=
  ⟨⟨fun _ ↦ α, fun _ ↦ β, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩, rfl, rfl⟩

/-- An example outside the print, which has one parameter `q` for all `s`: in type `A₂`, where
`m_{s₀s₁} = 3` is odd (`s₀`, `s₁` conjugate), no datum has `a_{s₀} = 0` and `a_{s₁} = 1`: the field
`conj` refuses unequal parameters on an odd edge.
See more: de Cataldo–Migliorini, *The decomposition theorem …*, §4.4, unnumbered, p. 67.
Catalogue: rt-def-hecke-algebra. -/
theorem not_exists_A2_heckeParameters_unequal :
    ¬ ∃ d : (CoxeterMatrix.A 2).HeckeParameters ℤ, d.a 0 = 0 ∧ d.a 1 = 1 := by
  rintro ⟨d, h0, h1⟩
  have ho : Odd ((CoxeterMatrix.A 2) 0 1) := ⟨1, by simp [CoxeterMatrix.A]⟩
  have h := (d.conj 0 1 ho).1
  rw [h0, h1] at h
  exact absurd h (by decide)

/-- An example outside the print: in type `B₂`, where `m_{s₀s₁} = 4` is even, the datum with
`a_{s₀} = 0`, `a_{s₁} = 1`, `b = 1` exists (unequal parameters, Lusztig's regime): the field `conj`
binds only odd edges. The print, with one `q` for all `s`, has no such datum.
See more: de Cataldo–Migliorini, *The decomposition theorem …*, §4.4, unnumbered, p. 67.
Catalogue: rt-def-hecke-algebra. -/
theorem exists_B2_heckeParameters_unequal :
    ∃ d : (CoxeterMatrix.B 2).HeckeParameters ℤ, d.a 0 = 0 ∧ d.a 1 = 1 := by
  refine ⟨⟨![0, 1], fun _ ↦ 1, fun i j h ↦ ?_⟩, rfl, rfl⟩
  fin_cases i <;> fin_cases j <;> simp_all [CoxeterMatrix.B] <;> revert h <;> decide

end CoxeterSystem.IwahoriSanity
end
