import Canon.HigherCat.ExtendedSingular
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.HigherCat.ExtendedSingular
import Canon.TangleGeneral.Labels.Proofs.Labelled
import Canon.TangleGeneral.Local.Proofs.Deformations

/-!
# Families which a reading makes smooth

Among the families of points of a space over extended simplices, those which a map to a normed
space reads smoothly form a subcomplex. If every family deforms to one read smoothly, keeping it
over the hyperplanes of faces where it was read smoothly, this subcomplex is a Kan complex and its
inclusion is a weak equivalence.

## Main definitions

* `TangleGeneral.Generation.smoothPart q`: the families which `q` reads smoothly.
* `TangleGeneral.Generation.HasSmoothing q`: the deformations relative to hyperplanes.

## Main results

* `TangleGeneral.Generation.HasSmoothing.kanComplex_smoothPart`
* `TangleGeneral.Generation.HasSmoothing.isWeakEquivalence_smoothPart_ι`
* `TangleGeneral.Generation.HasSmoothing.prod_fst`: a further factor changes nothing.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
open CartesianMonoidalCategory (fst)
open TangleGeneral.Labels (Labelled.param)
open scoped unitInterval

noncomputable section

namespace TangleGeneral.Generation

variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The families which `q` reads smoothly.** -/
def smoothPart (q : C(X, E)) :
    SSet.Subcomplex (ContinuousMap.yonedaPresheaf extSimplexTop X : SSet.{0}) where
  obj L := {x | ExtSimplex.IsSmooth fun s : ExtSimplex L.unop.len =>
    q ((show C(ExtSimplex L.unop.len, X) from x) s)}
  map f _ h := h.comp_map f.unop.toOrderHom

/-- A map with the values of a smooth one is smooth. -/
theorem isSmooth_congr {l : ℕ} {g h : ExtSimplex l → E} (hg : ExtSimplex.IsSmooth g)
    (e : ∀ s, g s = h s) : ExtSimplex.IsSmooth h :=
  let ⟨G, hG, hG'⟩ := hg
  ⟨G, hG, fun s => (hG' s).trans (e s)⟩

/-- **Families deform to ones read smoothly**, keeping them over any hyperplanes of faces on
which they are read smoothly. -/
def HasSmoothing (q : C(X, E)) : Prop :=
  ∀ (l : ℕ) (F : Finset (Fin (l + 1))) (x : C(ExtSimplex l, X)),
    (∀ i ∈ F, ∃ h, ExtSimplex.IsSmooth h ∧ ∀ s : ExtSimplex l, s.1 i = 0 → h s = q (x s)) →
      ∃ H : C(I × ExtSimplex l, X), (∀ s, H (0, s) = x s) ∧
        ExtSimplex.IsSmooth (fun s => q (H (1, s))) ∧
          ∀ i ∈ F, ∀ t s, s.1 i = 0 → H (t, s) = x s

namespace HasSmoothing

variable {q : C(X, E)} (hq : HasSmoothing q)

/-- The reading of a product through its first factor deforms as well. -/
theorem prod_fst (hq : HasSmoothing q) (D : Type) [TopologicalSpace D] :
    HasSmoothing (q.comp (ContinuousMap.fst : C(X × D, X))) := fun l F x hx => by
  obtain ⟨H, h₀, h₁, hF⟩ := hq l F (ContinuousMap.fst.comp x) hx
  exact ⟨H.prodMk ((ContinuousMap.snd.comp x).comp ContinuousMap.snd),
    fun s => Prod.ext (h₀ s) rfl, h₁, fun i hi t s hs => Prod.ext (hF i hi t s hs) rfl⟩

/-- A family read smoothly on a face is so on its hyperplane. -/
theorem exists_isSmooth_of_face {l : ℕ} (j : Fin (l + 2)) (x : C(ExtSimplex (l + 1), X))
    (h : ExtSimplex.IsSmooth fun z => q (x (ExtSimplex.map j.succAbove z))) :
    ∃ g, ExtSimplex.IsSmooth g ∧ ∀ s : ExtSimplex (l + 1), s.1 j = 0 → g s = q (x s) :=
  ⟨fun s => q (x (ExtSimplex.map j.succAbove (ExtSimplex.faceProj j s))),
    h.comp_map (Function.invFun j.succAbove),
    fun s hs => congrArg (fun t => q (x t)) (ExtSimplex.map_faceProj j s hs)⟩

include hq in
/-- **The families read smoothly form a Kan complex.** -/
theorem kanComplex_smoothPart : SSet.KanComplex (smoothPart q : SSet.{0}) := by
  classical
  rw [SSet.KanComplex.iff]
  intro n i f hf
  obtain ⟨τ, hτ⟩ := SSet.KanComplex.iff.1 (extSing.kanComplex X) (i := i)
    (fun j hj => f j hj ≫ (smoothPart q).ι)
    (by
      cases n with
      | zero => trivial
      | succ n =>
        intro j k hj hk hjk
        simpa only [Category.assoc] using congrArg (· ≫ (smoothPart q).ι) (hf j k hj hk hjk))
  let x : C(ExtSimplex (n + 1), X) := SSet.yonedaEquiv τ
  have hx : ∀ (j : Fin (n + 2)) (hj : j ≠ i) (z : ExtSimplex n),
      (show C(ExtSimplex n, X) from (SSet.yonedaEquiv (f j hj)).1) z =
        x (ExtSimplex.map j.succAbove z) := fun j hj z => by
    have h := congrArg SSet.yonedaEquiv (hτ j hj)
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp] at h
    have h' : (x.comp ⟨_, ExtSimplex.continuous_map j.succAbove⟩ : C(ExtSimplex n, X)) =
        (show C(ExtSimplex n, X) from (SSet.yonedaEquiv (f j hj)).1) := h
    exact (DFunLike.congr_fun h' z).symm
  obtain ⟨H, -, hsmooth, hF⟩ := hq (n + 1) (Finset.univ.erase i) x fun j hj =>
    exists_isSmooth_of_face j x (by
      have hji := Finset.ne_of_mem_erase hj
      have h := (SSet.yonedaEquiv (f j hji)).2
      exact isSmooth_congr h fun z => congrArg q (hx j hji z))
  let y : (smoothPart q : SSet.{0}) _⦋n + 1⦌ :=
    ⟨H.comp ((ContinuousMap.const _ (1 : I)).prodMk (ContinuousMap.id _)), hsmooth⟩
  refine ⟨SSet.yonedaEquiv.symm y, fun j hj => ?_⟩
  refine (SSet.stdSimplex.δ_comp_yonedaEquiv_symm y j).trans ?_
  rw [Equiv.symm_apply_eq]
  refine Subtype.ext (ContinuousMap.ext fun z => ?_)
  exact (hF j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩) 1 _
    (ExtSimplex.map_succAbove_val_self j z)).trans (hx j hj z).symm

include hq in
/-- **The families read smoothly include by a weak equivalence.** -/
theorem isWeakEquivalence_smoothPart_ι : Canon.IsWeakEquivalence (smoothPart q).ι := by
  classical
  have := hq.kanComplex_smoothPart
  let A := smoothPart q
  refine Canon.isWeakEquivalence_of_deformed_lifts (A.ι : (A : SSet.{0}) ⟶ _) (fst _ _) (fst _ _)
    (by simp [SSet.ι₀]) (by simp [SSet.ι₀]) rfl fun l a τ haτ => ?_
  let x : C(ExtSimplex l, X) := SSet.yonedaEquiv τ
  have hτ : ∀ {L : SimplexCategoryᵒᵖ} (z : (Δ[l] : SSet.{0}).obj L) (s : ExtSimplex L.unop.len),
      (show C(ExtSimplex L.unop.len, X) from τ.app L z) s =
        x (ExtSimplex.map (SSet.stdSimplex.objEquiv z).toOrderHom s) := fun {L} z s => by
    conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply τ]
    rfl
  obtain ⟨H, h₀, h₁, hF⟩ := hq l
    (Finset.univ.filter fun i => ∃ g, ExtSimplex.IsSmooth g ∧
      ∀ s : ExtSimplex l, s.1 i = 0 → g s = q (x s)) x
    fun i hi => (Finset.mem_filter.1 hi).2
  let G : (Δ[l] : SSet.{0}) ⊗ Δ[1] ⟶ ContinuousMap.yonedaPresheaf extSimplexTop X :=
    { app := fun L => ↾fun z => (show C(ExtSimplex L.unop.len, X) from
        H.comp ((Labelled.param z.2).prodMk
          ⟨ExtSimplex.map (SSet.stdSimplex.objEquiv z.1).toOrderHom,
            ExtSimplex.continuous_map _⟩))
      naturality := fun L L' g => ConcreteCategory.hom_ext _ _ fun z => by
        refine ContinuousMap.ext fun s => congrArg H (Prod.ext ?_ ?_)
        · exact congrArg (Set.projIcc (0 : ℝ) 1 zero_le_one)
            (ExtSimplex.affine_map g.unop.toOrderHom
              (fun j => (((SSet.stdSimplex.objEquiv z.2).toOrderHom j : ℕ) : ℝ)) s).symm
        · exact ExtSimplex.map_comp g.unop.toOrderHom (SSet.stdSimplex.objEquiv z.1).toOrderHom s }
  have hG₀ : SSet.ι₀ ≫ G = τ := SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun z =>
    ContinuousMap.ext fun s => by
      refine Eq.trans ?_ (hτ z s).symm
      refine Eq.trans ?_ (h₀ _)
      refine congrArg H (Prod.ext ?_ rfl)
      change Set.projIcc (0 : ℝ) 1 zero_le_one (ExtSimplex.affine (fun _ => ((0 : ℕ) : ℝ)) s) = 0
      rw [show ExtSimplex.affine (fun _ => ((0 : ℕ) : ℝ)) s = 0 by simp [ExtSimplex.affine]]
      exact Set.projIcc_left _
  have hend : ∀ (L : SimplexCategoryᵒᵖ) (z : (Δ[l] : SSet.{0}).obj L),
      (SSet.ι₁ ≫ G).app L z ∈ A.obj L := fun L z => by
    change ExtSimplex.IsSmooth _
    have h := h₁.comp_map (SSet.stdSimplex.objEquiv z).toOrderHom
    refine isSmooth_congr h fun s => congrArg (fun p => q (H p)) (Prod.ext ?_ rfl)
    change (1 : I) = Set.projIcc (0 : ℝ) 1 zero_le_one
      (ExtSimplex.affine (fun _ => ((1 : ℕ) : ℝ)) s)
    rw [show ExtSimplex.affine (fun _ => ((1 : ℕ) : ℝ)) s = 1 by simp [ExtSimplex.affine, s.2]]
    exact (Set.projIcc_right _).symm
  have hside : ∀ (L : SimplexCategoryᵒᵖ) (z : ((Δ[l] : SSet.{0}) ⊗ Δ[1]).obj L),
      z.1 ∈ (SSet.boundary l).obj L → G.app L z ∈ A.obj L := fun L z hz => by
    cases l with
    | zero => exact absurd (fun i => ⟨0, Subsingleton.elim (α := Fin 1) _ i⟩) hz
    | succ m =>
      obtain ⟨j, β, hβ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective
        (SSet.stdSimplex.objEquiv z.1) hz
      have hb : SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j) ∈
          (SSet.boundary (m + 1)).obj (op ⦋m⦌) := fun hs => by
        obtain ⟨i, hi⟩ := hs j
        exact Fin.succAbove_ne j i hi
      have hface : ExtSimplex.IsSmooth fun w => q (x (ExtSimplex.map j.succAbove w)) := by
        have e := congrArg (fun g => g.app (op ⦋m⦌)
          (⟨_, hb⟩ : (∂Δ[m + 1] : SSet.{0}).obj (op ⦋m⦌))) haτ
        have he : (show C(ExtSimplex m, X) from (a.app (op ⦋m⦌) ⟨_, hb⟩).1) =
            (show C(ExtSimplex m, X) from
              τ.app (op ⦋m⦌) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j))) := e
        refine isSmooth_congr (a.app _ ⟨_, hb⟩).2 fun w => congrArg q ?_
        have hw := hτ (L := op ⦋m⦌) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j)) w
        rw [Equiv.apply_symm_apply] at hw
        exact (DFunLike.congr_fun he w).trans hw
      have hj : j ∈ Finset.univ.filter fun i => ∃ g, ExtSimplex.IsSmooth g ∧
          ∀ s : ExtSimplex (m + 1), s.1 i = 0 → g s = q (x s) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, exists_isSmooth_of_face j x hface⟩
      change ExtSimplex.IsSmooth _
      have h := hface.comp_map β.toOrderHom
      refine isSmooth_congr h fun s => ?_
      have hmap : ExtSimplex.map (SSet.stdSimplex.objEquiv z.1).toOrderHom s =
          ExtSimplex.map j.succAbove (ExtSimplex.map β.toOrderHom s) := by
        rw [hβ]
        exact ExtSimplex.map_comp β.toOrderHom j.succAbove s
      refine congrArg q ?_
      change x _ = H (_, ExtSimplex.map (SSet.stdSimplex.objEquiv z.1).toOrderHom s)
      rw [hmap]
      exact (hF j hj _ _ (ExtSimplex.map_succAbove_val_self j _)).symm
  let T : Δ[l] ⟶ (A : SSet.{0}) := Subfunctor.lift (SSet.ι₁ ≫ G) (by
    rintro L - ⟨z, rfl⟩
    exact hend L z)
  let R : (∂Δ[l] : SSet.{0}) ⊗ Δ[1] ⟶ (A : SSet.{0}) :=
    Subfunctor.lift ((∂Δ[l]).ι ▷ _ ≫ G) (by
      rintro L - ⟨z, rfl⟩
      exact hside L _ z.1.2)
  refine ⟨T, G, R, ?_, ?_, ?_, rfl, rfl⟩
  · rw [← cancel_mono A.ι]
    change SSet.ι₀ ≫ (∂Δ[l]).ι ▷ _ ≫ G = _
    rw [SSet.ι₀_comp_assoc, hG₀, ← haτ]
    simp [SSet.ι₁]
  · rw [← cancel_mono A.ι]
    change SSet.ι₁ ≫ (∂Δ[l]).ι ▷ _ ≫ G = (∂Δ[l]).ι ≫ SSet.ι₁ ≫ G
    rw [SSet.ι₁_comp_assoc]
  · rw [hG₀]
    simp [SSet.ι₁]

end HasSmoothing

end TangleGeneral.Generation
