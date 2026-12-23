import Canon.AlgebraicGeometry.IndScheme.IndPro
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

open CategoryTheory Limits Opposite

namespace RT.Witnesses.AlgebraicGeometry.IndScheme.IndPro

open _root_.AlgebraicGeometry AlgebraicGeometry.AffineSpace

/-- `𝔸(m ⊕ n; S) ≅ 𝔸(n; 𝔸(m; S))` over `𝔸(m; S)`. -/
noncomputable def sumIso (m n : Type) (S : Scheme.{0}) : 𝔸(m ⊕ n; S) ≅ 𝔸(n; 𝔸(m; S)) where
  hom := homOfVector (reindex Sum.inl S) (fun j => coord S (Sum.inr j))
  inv := homOfVector (𝔸(n; 𝔸(m; S)) ↘ 𝔸(m; S) ≫ 𝔸(m; S) ↘ S)
    (Sum.elim (fun i => (𝔸(n; 𝔸(m; S)) ↘ 𝔸(m; S)).appTop (coord S i)) (coord _))
  hom_inv_id := by
    apply hom_ext
    · rw [Category.assoc, homOfVector_over, ← Category.assoc, homOfVector_over, reindex_over,
        Category.id_comp]
    · rintro (i | j)
      · simp only [Scheme.Hom.comp_appTop, CategoryTheory.comp_apply, homOfVector_appTop_coord,
          Sum.elim_inl, Scheme.Hom.id_appTop, CategoryTheory.id_apply]
        rw [← CategoryTheory.comp_apply, ← Scheme.Hom.comp_appTop, homOfVector_over,
          reindex_appTop_coord]
      · simp only [Scheme.Hom.comp_appTop, CategoryTheory.comp_apply, homOfVector_appTop_coord,
          Sum.elim_inr, Scheme.Hom.id_appTop, CategoryTheory.id_apply]
  inv_hom_id := by
    apply hom_ext
    · rw [Category.assoc, homOfVector_over, Category.id_comp]
      apply hom_ext
      · rw [Category.assoc, reindex_over, homOfVector_over]
      · intro i
        simp only [Scheme.Hom.comp_appTop, CategoryTheory.comp_apply, reindex_appTop_coord,
          homOfVector_appTop_coord, Sum.elim_inl]
    · intro j
      simp only [Scheme.Hom.comp_appTop, CategoryTheory.comp_apply, homOfVector_appTop_coord,
        Sum.elim_inr, Scheme.Hom.id_appTop, CategoryTheory.id_apply]

theorem sumIso_hom_over (m n : Type) (S : Scheme.{0}) :
    (sumIso m n S).hom ≫ 𝔸(n; 𝔸(m; S)) ↘ 𝔸(m; S) = reindex Sum.inl S :=
  homOfVector_over _ _

theorem reindex_comp_fun {n₁ n₂ n₃ : Type} (i : n₁ → n₂) (j : n₂ → n₃) (S : Scheme.{0}) :
    reindex (j ∘ i) S = reindex j S ≫ reindex i S := by
  apply hom_ext
  · simp
  · intro a
    simp only [reindex_appTop_coord, Scheme.Hom.comp_appTop, CategoryTheory.comp_apply,
      Function.comp_apply]

theorem reindex_id_fun {n : Type} (S : Scheme.{0}) : reindex (fun i : n => i) S = 𝟙 _ :=
  reindex_id S

/-- Reindexing along an equivalence is an isomorphism. -/
noncomputable def reindexIso {m n : Type} (σ : m ≃ n) (S : Scheme.{0}) : 𝔸(n; S) ≅ 𝔸(m; S) where
  hom := reindex σ S
  inv := reindex σ.symm S
  hom_inv_id := by
    rw [← reindex_comp_fun, ← reindex_id_fun]
    congr 1
    exact funext σ.apply_symm_apply
  inv_hom_id := by
    rw [← reindex_comp_fun, ← reindex_id_fun]
    congr 1
    exact funext σ.symm_apply_apply

/-- A morphism globally isomorphic to a projection `𝔸ⁿ_Y → Y` is an affine bundle. -/
theorem isAffineBundle_of_iso {X Y : Scheme.{0}} (p : X ⟶ Y) (n : ℕ)
    (e : X ≅ 𝔸(ULift.{0} (Fin n); Y)) (he : e.hom ≫ 𝔸(ULift.{0} (Fin n); Y) ↘ Y = p) :
    IsAffineBundle p := by
  intro y
  refine ⟨⊤, n, trivial, X.topIso ≪≫ e ≪≫
    (AffineSpace.functor.obj (op (ULift.{0} (Fin n)))).mapIso Y.topIso.symm, ?_⟩
  rw [← cancel_mono (Scheme.Opens.ι _), morphismRestrict_ι]
  change (X.topIso.hom ≫ e.hom ≫ AffineSpace.map _ Y.topIso.inv) ≫
    𝔸(ULift.{0} (Fin n); (⊤ : Y.Opens).toScheme) ↘ (⊤ : Y.Opens).toScheme ≫
      (⊤ : Y.Opens).ι = (⊤ : X.Opens).ι ≫ p
  simp only [Category.assoc, map_over_assoc, Scheme.toIso_inv_ι, Category.comp_id,
    Scheme.topIso_hom, he]

/-- The splitting `Fin μ ⊕ Fin (ν - μ) ≃ Fin ν` (first `μ` coordinates, then the rest). -/
def finSplit {μ ν : ℕ} (h : μ ≤ ν) : Fin μ ⊕ ULift.{0} (Fin (ν - μ)) ≃ Fin ν where
  toFun := Sum.elim (fun i => ⟨i, by omega⟩) (fun j => ⟨μ + j.down, by omega⟩)
  invFun i := if hi : (i : ℕ) < μ then Sum.inl ⟨i, hi⟩ else
    Sum.inr ⟨⟨i - μ, by omega⟩⟩
  left_inv := by
    rintro (i | ⟨j⟩)
    · simp [i.isLt]
    · simp
  right_inv := by
    intro i
    by_cases hi : (i : ℕ) < μ
    · simp [hi]
    · simp only [hi, dite_false, Sum.elim_inr]
      ext
      simp only
      omega

variable (k : Type) [Field k]

/-- `𝔸^μ_k`, the `μ`-jets of the affine line. -/
noncomputable abbrev jetSpace (μ : ℕ) : Over (Spec (CommRingCat.of k)) :=
  Over.mk (𝔸(Fin μ; Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k))

/-- The truncation `𝔸^ν → 𝔸^μ` (`μ ≤ ν`), forgetting the last `ν - μ` coordinates. -/
noncomputable def jetTruncation {μ ν : ℕ} (h : μ ≤ ν) : jetSpace k ν ⟶ jetSpace k μ :=
  Over.homMk (reindex (Fin.castLE h) _) (reindex_over _ _)

theorem jetTruncation_id {μ : ℕ} (h : μ ≤ μ) : jetTruncation k h = 𝟙 _ :=
  Over.OverMorphism.ext (reindex_id _)

theorem jetTruncation_comp {μ ν ρ : ℕ} (h₁ : μ ≤ ν) (h₂ : ν ≤ ρ) (h₃ : μ ≤ ρ) :
    jetTruncation k h₃ = jetTruncation k h₂ ≫ jetTruncation k h₁ :=
  Over.OverMorphism.ext (reindex_comp_fun (Fin.castLE h₁) (Fin.castLE h₂) _)

/-- The jet tower `ℕᵒᵖ ⥤ Over (Spec k)`, `μ ↦ 𝔸^μ`. -/
noncomputable def jetTower : ℕᵒᵖ ⥤ Over (Spec (CommRingCat.of k)) where
  obj μ := jetSpace k μ.unop
  map f := jetTruncation k (leOfHom f.unop)
  map_id _ := jetTruncation_id k _
  map_comp _ _ := jetTruncation_comp k _ _ _

theorem isAffineBundle_jetTruncation {μ ν : ℕ} (h : μ ≤ ν) :
    IsAffineBundle (jetTruncation k h).left := by
  refine isAffineBundle_of_iso _ (ν - μ)
    (reindexIso (finSplit h) _ ≪≫ sumIso (Fin μ) _ _) ?_
  change reindex (finSplit h) _ ≫ (sumIso _ _ _).hom ≫
    𝔸(ULift.{0} (Fin (ν - μ)); 𝔸(Fin μ; Spec (CommRingCat.of k))) ↘ _ = reindex (Fin.castLE h) _
  rw [sumIso_hom_over, ← reindex_comp_fun]
  rfl

theorem smooth_jetSpace (μ : ℕ) : Smooth (jetSpace k μ).hom := by
  have e : 𝔸(Fin μ; Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k) =
      (SpecIso (Fin μ) (CommRingCat.of k)).hom ≫ (SpecIso (Fin μ) (CommRingCat.of k)).inv ≫
        𝔸(Fin μ; Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k) :=
    (Iso.hom_inv_id_assoc _ _).symm
  change Smooth (𝔸(Fin μ; Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k))
  rw [e, SpecIso_inv_over]
  have : Smooth (Spec.map (CommRingCat.ofHom
      (MvPolynomial.C (σ := Fin μ) (R := CommRingCat.of k)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth), RingHom.Smooth]
    convert! (⟨inferInstance, inferInstance⟩ : Algebra.Smooth k (MvPolynomial (Fin μ) k))
    exact Algebra.algebra_ext _ _ fun _ ↦ rfl
  infer_instance

theorem isSeparated_jetSpace (μ : ℕ) : IsSeparated (jetSpace k μ).hom :=
  IsSeparated.of_isAffineHom (𝔸(Fin μ; Spec (CommRingCat.of k)) ↘ _)

/-- The jet tower of the affine line as Ginzburg's data over `ℕ`: `M_{μ/λ} = 𝔸^μ_k`, the
projections `p_{ν,μ} : 𝔸^ν → 𝔸^μ` are the jet truncations (affine bundles of rank `ν - μ`), the
imbeddings `j_{α,β}` are identities; `M̂_α` is the arc space `𝔸¹[[t]]`.
Catalogue: rt-def-formal-combinatorial-data-ind-pro-algebraic-variety. -/
noncomputable def jetData : IndProData k ℕ where
  directed := inferInstance
  tower l := (Monotone.functor (f := fun μ : Set.Ici l => (μ : ℕ)) fun _ _ h => h).op ⋙
    jetTower k
  smooth _ μ := smooth_jetSpace k _
  locallyOfFiniteType _ _ := inferInstanceAs
    (LocallyOfFiniteType (𝔸(Fin _; Spec (CommRingCat.of k)) ↘ _))
  quasiCompact _ _ := inferInstanceAs
    (QuasiCompact (𝔸(Fin _; Spec (CommRingCat.of k)) ↘ _))
  isSeparated _ _ := isSeparated_jetSpace k _
  isAffineBundle _ _ _ f := isAffineBundle_jetTruncation k _
  j _ := { app := fun _ => 𝟙 _ }
  isOpenImmersion _ μ := by exact (inferInstance : IsOpenImmersion (𝟙 (jetSpace k μ.unop.1).left))
  j_refl _ _ _ := rfl
  j_trans _ _ _ _ := (Category.comp_id _).symm
  isPullback _ _ _ _ := IsPullback.id_horiz _

/-- The jet tower of the affine line over `ℚ` as Ginzburg's data over `ℕ` (`M_{μ/λ} = 𝔸^μ_ℚ`).
Catalogue: rt-def-formal-combinatorial-data-ind-pro-algebraic-variety. -/
noncomputable def jetDataRat : IndProData ℚ ℕ := jetData ℚ

end RT.Witnesses.AlgebraicGeometry.IndScheme.IndPro
