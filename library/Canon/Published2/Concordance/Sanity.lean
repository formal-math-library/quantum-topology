import Canon.Published2.Concordance
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Homotopy.Basic

/-!
# Tests of the concordance relation
-/

namespace Published2.Concordance.Sanity

open CategoryTheory Manifold Opposite TopologicalSpace Topology
open scoped ContDiff

universe w

/-! ### Manifolds without boundary -/

/-- The morphisms from the real line to itself are the smooth functions. -/
theorem exists_hom_real_iff (f : ℝ → ℝ) :
    (∃ φ : (⟨⟨ℝ, ℝ, 𝓘(ℝ, ℝ), ℝ⟩⟩ : Base) ⟶ ⟨⟨ℝ, ℝ, 𝓘(ℝ, ℝ), ℝ⟩⟩, φ.1 = f) ↔ ContDiff ℝ ∞ f :=
  ⟨fun ⟨φ, hφ⟩ => hφ ▸ contMDiff_iff_contDiff.1 φ.2, fun h => ⟨⟨f, h.contMDiff⟩, rfl⟩⟩

/-- The unit interval is no manifold without boundary. -/
theorem obj_ne_unitInterval (X : Base) :
    X.obj ≠ ⟨EuclideanSpace ℝ (Fin 1), EuclideanHalfSpace 1, 𝓡∂ 1, Set.Icc (0 : ℝ) 1⟩ := by
  intro h
  have h1 : BoundarylessManifold (𝓡∂ 1) (Set.Icc (0 : ℝ) 1) := by
    have h2 := X.boundaryless
    rwa [h] at h2
  have h2 := ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡∂ 1) (M := Set.Icc (0 : ℝ) 1)
  rw [boundary_Icc] at h2
  exact (Set.insert_nonempty _ _).ne_empty h2

variable {F : Baseᵒᵖ ⥤ Type w} {X Y : Base} {A B : Set X.obj.M}

/-! ### Elements that agree near a subset -/

/-- The open submanifold `U` of `X`. -/
private noncomputable abbrev ofOpens (X : Base) (U : Opens X.obj.M) : Base :=
  ⟨X.obj.ofOpens U⟩

/-- The inclusion of the open submanifold `U` in `X`. -/
private noncomputable abbrev incl (X : Base) (U : Opens X.obj.M) : ofOpens X U ⟶ X :=
  (⟨Subtype.val, contMDiff_subtype_val⟩ : C^∞⟮X.obj.I, U; X.obj.I, X.obj.M⟯)

/-- Pullbacks of elements along composites. -/
private theorem map_map {X Y Z : Base} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (s : F.obj (op Z)) :
    F.map φ.op (F.map ψ.op s) = F.map (φ ≫ ψ).op s := by
  simp

/-- Elements that agree near a subset agree near the smaller ones. -/
theorem AgreeNear.mono {s t : F.obj (op X)} (h : AgreeNear F B s t) (hAB : A ⊆ B) :
    AgreeNear F A s t :=
  h.imp fun _ hU => ⟨hAB.trans hU.1, hU.2⟩

/-- Pullback along a map preserves that elements agree near a subset. -/
theorem AgreeNear.map {s t : F.obj (op X)} (h : AgreeNear F A s t) (φ : Y ⟶ X) :
    AgreeNear F (φ.1 ⁻¹' A) (F.map φ.op s) (F.map φ.op t) := by
  obtain ⟨U, hAU, h⟩ := h
  let V : Opens Y.obj.M := ⟨φ.1 ⁻¹' U, U.2.preimage φ.2.continuous⟩
  refine ⟨V, Set.preimage_mono hAU, ?_⟩
  let ψ : C^∞⟮Y.obj.I, V; X.obj.I, U⟯ := ⟨fun y => ⟨φ.1 y, y.2⟩,
    (ContMDiff.subtypeVal_comp_iff U _).1 (φ.2.comp contMDiff_subtype_val)⟩
  let ψ' : ofOpens Y V ⟶ ofOpens X U := ψ
  change F.map (incl Y V).op (F.map φ.op s) = F.map (incl Y V).op (F.map φ.op t)
  rw [map_map, map_map, show incl Y V ≫ φ = ψ' ≫ incl X U from rfl, ← map_map, ← map_map]
  exact congrArg (F.map ψ'.op) h

/-- Elements that agree near the whole manifold are equal. -/
theorem agreeNear_univ_iff {s t : F.obj (op X)} : AgreeNear F Set.univ s t ↔ s = t := by
  refine ⟨fun ⟨U, hU, h⟩ => ?_, fun h => ⟨⊤, Set.subset_univ _, congrArg _ h⟩⟩
  obtain rfl : U = ⊤ := top_le_iff.1 fun x _ => hU (Set.mem_univ x)
  let r : C^∞⟮X.obj.I, X.obj.M; X.obj.I, (⊤ : Opens X.obj.M)⟯ :=
    ⟨fun x => ⟨x, trivial⟩, (ContMDiff.subtypeVal_comp_iff ⊤ _).1 contMDiff_id⟩
  let r' : X ⟶ ofOpens X ⊤ := r
  have h' : ∀ s : F.obj (op X), F.map r'.op (F.map (incl X ⊤).op s) = s := fun s => by
    rw [map_map, show r' ≫ incl X ⊤ = 𝟙 X from rfl]
    simp
  rw [← h' s, ← h' t]
  exact congrArg (F.map r'.op) h

/-- To agree near a subset is an equivalence relation. -/
theorem equivalence_agreeNear : Equivalence (AgreeNear F A) where
  refl s := ⟨⊤, Set.subset_univ _, rfl⟩
  symm h := h.imp fun _ hU => ⟨hU.1, hU.2.symm⟩
  trans := by
    rintro s t u ⟨U, hAU, h⟩ ⟨V, hAV, h'⟩
    refine ⟨U ⊓ V, Set.subset_inter hAU hAV, ?_⟩
    let i : ofOpens X (U ⊓ V) ⟶ ofOpens X U :=
      (⟨Opens.inclusion inf_le_left, contMDiff_inclusion _⟩ :
        C^∞⟮X.obj.I, (U ⊓ V : Opens X.obj.M); X.obj.I, U⟯)
    let j : ofOpens X (U ⊓ V) ⟶ ofOpens X V :=
      (⟨Opens.inclusion inf_le_right, contMDiff_inclusion _⟩ :
        C^∞⟮X.obj.I, (U ⊓ V : Opens X.obj.M); X.obj.I, V⟯)
    have hi (s : F.obj (op X)) :
        F.map (incl X (U ⊓ V)).op s = F.map i.op (F.map (incl X U).op s) :=
      (map_map i (incl X U) s).symm
    have hj (s : F.obj (op X)) :
        F.map (incl X (U ⊓ V)).op s = F.map j.op (F.map (incl X V).op s) :=
      (map_map j (incl X V) s).symm
    exact ((hi s).trans (congrArg (F.map i.op) h)).trans ((hi t).symm.trans
      ((hj t).trans ((congrArg (F.map j.op) h').trans (hj u).symm)))

/-! ### Concordance is an equivalence relation -/

/-- The product of `X` with the real line. -/
private noncomputable abbrev cylinder (X : Base) : Base :=
  ⟨⟨X.obj.E × ℝ, ModelProd X.obj.H ℝ, X.obj.I.prod 𝓘(ℝ, ℝ), X.obj.M × ℝ⟩⟩

/-- The change of the parameter of a cylinder by an affine function. -/
private noncomputable def reparam (X : Base) (a b : ℝ) : cylinder X ⟶ cylinder X :=
  (⟨fun p => (p.1, a * p.2 + b), contMDiff_fst.prodMk
    (((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff.comp contMDiff_snd)⟩ :
      C^∞⟮X.obj.I.prod 𝓘(ℝ, ℝ), X.obj.M × ℝ; X.obj.I.prod 𝓘(ℝ, ℝ), X.obj.M × ℝ⟯)

/-- The projection of a cylinder. -/
private noncomputable def proj (X : Base) : cylinder X ⟶ X :=
  ContMDiffMap.fst

/-- Pullback by a change of the parameter. -/
private theorem AgreeNear.reparam {A : Set (cylinder X).obj.M} {s : F.obj (op (cylinder X))}
    {t : F.obj (op X)} (h : AgreeNear F A s (F.map (proj X).op t)) (a b : ℝ) :
    AgreeNear F ((reparam X a b).1 ⁻¹' A) (F.map (reparam X a b).op s)
      (F.map (proj X).op t) := by
  have h' := AgreeNear.map h (Sanity.reparam X a b)
  rwa [map_map] at h'

/-- Every element is concordant to itself. -/
theorem isConcordant_refl (s : F.obj (op X)) : IsConcordant F s s :=
  ⟨F.map (proj X).op s, equivalence_agreeNear.refl _, equivalence_agreeNear.refl _⟩

/-- Concordance is symmetric. -/
theorem IsConcordant.symm {s t : F.obj (op X)} (h : IsConcordant F s t) : IsConcordant F t s := by
  obtain ⟨r, h0, h1⟩ := h
  refine ⟨F.map (reparam X (-1) 1).op r, AgreeNear.mono (AgreeNear.reparam h1 (-1) 1)
    fun p hp => ?_, AgreeNear.mono (AgreeNear.reparam h0 (-1) 1) fun p hp => ?_⟩
  · have hp : p.2 ≤ 0 := hp
    change 1 ≤ -1 * p.2 + 1
    linarith
  · have hp : 1 ≤ p.2 := hp
    change -1 * p.2 + 1 ≤ 0
    linarith

/-- If elements that agree on an overlap of two open subsets can be glued, concordance is
transitive. -/
theorem IsConcordant.trans {s t u : F.obj (op X)}
    (hF : ∀ (Y : Base) (U V : Opens Y.obj.M) (s t : F.obj (op Y)), U ⊔ V = ⊤ →
      AgreeNear F (U ⊓ V : Opens Y.obj.M) s t → ∃ r, AgreeNear F U r s ∧ AgreeNear F V r t)
    (h : IsConcordant F s t) (h' : IsConcordant F t u) : IsConcordant F s u := by
  obtain ⟨q, h0, h1⟩ := h
  obtain ⟨r, h0', h1'⟩ := h'
  let U : Opens (cylinder X).obj.M :=
    ⟨Prod.snd ⁻¹' Set.Iio (2 / 3 : ℝ), isOpen_Iio.preimage continuous_snd⟩
  let V : Opens (cylinder X).obj.M :=
    ⟨Prod.snd ⁻¹' Set.Ioi (1 / 3 : ℝ), isOpen_Ioi.preimage continuous_snd⟩
  have hcov : U ⊔ V = ⊤ := eq_top_iff.2 fun p _ => (lt_or_ge p.2 (2 / 3 : ℝ)).imp id
    fun h => (show (1 / 3 : ℝ) < 2 / 3 by norm_num).trans_le h
  have hUV : AgreeNear F (U ⊓ V : Opens (cylinder X).obj.M) (F.map (reparam X 3 0).op q)
      (F.map (reparam X 3 (-2)).op r) := by
    refine equivalence_agreeNear.trans (AgreeNear.mono (AgreeNear.reparam h1 3 0) fun p hp => ?_)
      (equivalence_agreeNear.symm (AgreeNear.mono (AgreeNear.reparam h0' 3 (-2)) fun p hp => ?_))
    · show 1 ≤ 3 * p.2 + 0
      linarith [show 1 / 3 < p.2 from hp.2]
    · show 3 * p.2 + -2 ≤ 0
      linarith [show p.2 < 2 / 3 from hp.1]
  obtain ⟨p, hp, hp'⟩ := hF (cylinder X) U V _ _ hcov hUV
  refine ⟨p, equivalence_agreeNear.trans (AgreeNear.mono hp fun p hp => ?_)
      (AgreeNear.mono (AgreeNear.reparam h0 3 0) fun p hp => ?_),
    equivalence_agreeNear.trans (AgreeNear.mono hp' fun p hp => ?_)
      (AgreeNear.mono (AgreeNear.reparam h1' 3 (-2)) fun p hp => ?_)⟩
  · show p.2 < 2 / 3
    linarith [show p.2 ≤ 0 from hp]
  · show 3 * p.2 + 0 ≤ 0
    linarith [show p.2 ≤ 0 from hp]
  · show 1 / 3 < p.2
    linarith [show 1 ≤ p.2 from hp]
  · show 1 ≤ 3 * p.2 + -2
    linarith [show 1 ≤ p.2 from hp]

/-! ### Maps to a manifold -/

/-- Two maps to a manifold agree near a subset when they take the same values near it. -/
theorem agreeNear_yoneda_iff {A : Set X.obj.M} (f g : X ⟶ Y) :
    AgreeNear (yoneda.obj Y) A f g ↔ ∀ᶠ x in 𝓝ˢ A, f.1 x = g.1 x := by
  rw [eventually_nhdsSet_iff_exists]
  constructor
  · rintro ⟨U, hAU, h⟩
    exact ⟨U, U.2, hAU, fun x hx => congrArg (fun k => k.1 ⟨x, hx⟩) h⟩
  · rintro ⟨U, hU, hAU, h⟩
    exact ⟨⟨U, hU⟩, hAU, Subtype.ext (funext fun x => h x x.2)⟩

/-- Two maps to a manifold are concordant exactly when they are smoothly homotopic. -/
theorem isConcordant_yoneda_iff (f g : X ⟶ Y) : IsConcordant (yoneda.obj Y) f g ↔
    ∃ H : C^∞⟮X.obj.I.prod 𝓘(ℝ, ℝ), X.obj.M × ℝ; Y.obj.I, Y.obj.M⟯,
      ∀ x, H (x, 0) = f.1 x ∧ H (x, 1) = g.1 x := by
  constructor
  · rintro ⟨s, h0, h1⟩
    have h0' := (agreeNear_yoneda_iff _ _).1 h0
    have h1' := (agreeNear_yoneda_iff _ _).1 h1
    exact ⟨s, fun x => ⟨h0'.self_of_nhdsSet (x, 0) (le_refl (0 : ℝ)),
      h1'.self_of_nhdsSet (x, 1) (le_refl (1 : ℝ))⟩⟩
  · rintro ⟨H, hH⟩
    have hφ : ContMDiff (X.obj.I.prod 𝓘(ℝ, ℝ)) (X.obj.I.prod 𝓘(ℝ, ℝ)) ∞
        fun p : X.obj.M × ℝ => (p.1, Real.smoothTransition (3 * p.2 - 1)) :=
      contMDiff_fst.prodMk ((Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff.comp contMDiff_snd)
    refine ⟨H.comp ⟨_, hφ⟩, (agreeNear_yoneda_iff _ _).2 ?_,
      (agreeNear_yoneda_iff _ _).2 ?_⟩
    · refine eventually_nhdsSet_iff_exists.2 ⟨Prod.snd ⁻¹' Set.Iio (1 / 3),
        isOpen_Iio.preimage continuous_snd, fun p hp => ?_, fun p hp => ?_⟩
      · exact (show p.2 ≤ 0 from hp).trans_lt (by norm_num)
      · have hp' : 3 * p.2 - 1 ≤ 0 := by linarith [show p.2 < 1 / 3 from hp]
        exact (congrArg (fun t : ℝ => H (p.1, t))
          (Real.smoothTransition.zero_of_nonpos hp')).trans (hH p.1).1
    · refine eventually_nhdsSet_iff_exists.2 ⟨Prod.snd ⁻¹' Set.Ioi (2 / 3),
        isOpen_Ioi.preimage continuous_snd, fun p hp => ?_, fun p hp => ?_⟩
      · exact (show (2 / 3 : ℝ) < 1 by norm_num).trans_le (show 1 ≤ p.2 from hp)
      · have hp' : 1 ≤ 3 * p.2 - 1 := by linarith [show 2 / 3 < p.2 from hp]
        exact (congrArg (fun t : ℝ => H (p.1, t))
          (Real.smoothTransition.one_of_one_le hp')).trans (hH p.1).2

/-- Two smooth real functions on a manifold are concordant. -/
theorem isConcordant_real (f g : X ⟶ ⟨⟨ℝ, ℝ, 𝓘(ℝ, ℝ), ℝ⟩⟩) :
    IsConcordant (yoneda.obj _) f g := by
  let f' : C^∞⟮X.obj.I, X.obj.M; 𝓘(ℝ, ℝ), ℝ⟯ := f
  let g' : C^∞⟮X.obj.I, X.obj.M; 𝓘(ℝ, ℝ), ℝ⟯ := g
  exact (isConcordant_yoneda_iff f g).2 ⟨⟨fun p => (1 - p.2) * f' p.1 + p.2 * g' p.1,
    ((contMDiff_const.sub contMDiff_snd).mul (f'.contMDiff.comp contMDiff_fst)).add
      (contMDiff_snd.mul (g'.contMDiff.comp contMDiff_fst))⟩, fun x =>
    ⟨(by simp : (1 - 0) * f' x + 0 * g' x = f' x), (by simp : (1 - 1) * f' x + 1 * g' x = g' x)⟩⟩

/-- Concordant maps to a manifold are homotopic. -/
theorem homotopic_of_isConcordant (f g : X ⟶ Y) (h : IsConcordant (yoneda.obj Y) f g) :
    ContinuousMap.Homotopic ⟨f.1, f.2.continuous⟩ ⟨g.1, g.2.continuous⟩ := by
  obtain ⟨H, hH⟩ := (isConcordant_yoneda_iff f g).1 h
  exact ⟨⟨⟨fun p => H (p.2, p.1), by have := H.2.continuous; fun_prop⟩, fun x => (hH x).1,
    fun x => (hH x).2⟩⟩

end Published2.Concordance.Sanity
