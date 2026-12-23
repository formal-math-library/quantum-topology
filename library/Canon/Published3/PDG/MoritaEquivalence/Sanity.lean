import Canon.Lemmas.Links3.PDG.ColumnModule
import Canon.Lemmas.Links3.PDG.Point
import Canon.Lemmas.Links3.PDG.TensorTriangle
import Canon.Lemmas.PDG.Derived.Acyclic
import Canon.Lemmas.PDG.Morita.RegularTensor
import Canon.Published3.PDG.MoritaEquivalence

/-!
# Tests for Morita equivalences of derived categories of p-DG modules

Tensoring with a p-DG module is always a triangulated functor, so a module gives a derived Morita
equivalence if tensoring is an equivalence of categories.  The ground field gives one with itself,
and the column module `kⁿ` one with the matrix algebra, if `n` is not zero in `k`.  Over an algebra
whose unit is a boundary no module gives one, because its derived category is zero.
-/

namespace Published3.PDG.MoritaEquivalenceSanity

open CategoryTheory

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} [Fact p.Prime] [CharP k p] {A : PDG.Alg k p δ}

/-- Property. It is enough that tensoring is an equivalence of categories, because it commutes with
the suspension and keeps exact triangles for every module. -/
theorem isMoritaEquivalence_iff (M : PDG.Mod A) :
    IsMoritaEquivalence M ↔ (derivedTensor (B := ground k p δ) M).IsEquivalence :=
  ⟨fun h => h.1, fun h => ⟨h, M.derivedTensorSuspension, fun _ _ _ _ _ _ =>
    M.isExactTriple_derivedTensor⟩⟩

/-- Property. The terms of every exact triangle over `A` are the images of those of an exact
triangle over the ground field. -/
theorem exists_isExactTriple {M : PDG.Mod A} (hM : IsMoritaEquivalence M)
    {X Y Z : PDG.DerivedCategory A} {f : X ⟶ Y} {g : Y ⟶ Z}
    {w : Z ⟶ (PDG.DerivedCategory.suspension A).obj X} (h : PDG.IsExactTriple f g w) :
    ∃ X' Y' Z' : PDG.DerivedCategory (ground k p δ),
      (∃ f' g' w', PDG.IsExactTriple (X := X') (Y := Y') (Z := Z') f' g' w') ∧
        Nonempty ((derivedTensor M).obj X' ≅ X) ∧ Nonempty ((derivedTensor M).obj Y' ≅ Y) ∧
          Nonempty ((derivedTensor M).obj Z' ≅ Z) :=
  M.exists_isExactTriple_of_isEquivalence hM.1 h

variable (k p δ) in
/-- Example. The ground field as a module over itself. -/
theorem isMoritaEquivalence_regular : IsMoritaEquivalence (PDG.Mod.regular (ground k p δ)) := by
  obtain ⟨e⟩ := PDG.Ground.nonempty_derivedTensor_regular_iso (B := ground k p δ)
    (PDG.Ground.bijective_algebraMap k p δ)
  exact (isMoritaEquivalence_iff _).2 (Functor.isEquivalence_of_iso e.symm)

variable (k p δ) in
/-- Example. The column module `kⁿ` over the algebra of endomorphisms of `kⁿ`. -/
theorem isMoritaEquivalence_column (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) :
    IsMoritaEquivalence (Column.column k p δ n) :=
  (isMoritaEquivalence_iff _).2 (Column.isMorita_column k p δ n hn).isEquivalence

/-- Failing example. If `∂ b = 1` in `A`, no p-DG module over `A` gives a Morita equivalence. -/
theorem not_isMoritaEquivalence_of_d_eq_one {b : A.carrier}
    (hb : b ∈ A.grading (-δ)) (hb1 : A.d b = 1) (M : PDG.Mod A) : ¬ IsMoritaEquivalence M := by
  rintro ⟨h, -⟩
  let F := derivedTensor (B := ground k p δ) M
  let P := Point.point k p δ
  have h0 := PDG.isZero_of_d_eq_one hb hb1 (F.obj (PDG.toDerived P))
  have h1 : 𝟙 P = 0 := Point.eq_of_derived (PDG.Ground.bijective_algebraMap k p δ) rfl rfl
    (F.map_injective (h0.eq_of_src _ _))
  exact one_ne_zero (α := k) (congrArg (fun f : P ⟶ P => f.toLinearMap (1 : k)) h1)

end Published3.PDG.MoritaEquivalenceSanity
