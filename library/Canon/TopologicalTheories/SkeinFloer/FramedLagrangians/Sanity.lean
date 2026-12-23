/-
Tests for the framed Lagrangians of a Heegaard splitting.
-/
import Canon.TopologicalTheories.SkeinFloer.FramedLagrangians
import Canon.TopologicalTheories.SkeinFloer.SplittingMarking.Sanity
import Canon.TopologicalTheories.SkeinFloer.TwistedSurface.Sanity
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Examples.CleanExamples
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Forms.TwistedForm
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.BasisChange
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.CliffordLoop
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.FramedPair
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Family.MarkedFamily
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.FramedTangents
import Canon.Lemmas.Manifold3.LensSpace.Classification
import Canon.Lemmas.Manifold3.LensSpace.ProjectionSplitting
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.NumberTheory.Modular

/-!
# Tests for the framed Lagrangians

Each Lagrangian is a closed copy of `SL₂(ℂ)^g`,
wholly inside the neighbourhood of the twisted character variety; their intersection is the
representation variety of the manifold; for the genus one splitting of the three-sphere the
Lagrangians differ and for `L(2, 1)` they meet in more than one point. The velocities of curves in
each Lagrangian form frames of unit volume; the form of the pair vanishes on such velocities and
each Lagrangian is maximal isotropic; for standard generators the first is cut out by `Aᵢ = 1`;
the ambient manifold holds all representations of the surface group and the form has value `2` at
the trivial one of the torus; another choice of free bases changes the volume forms by a constant
factor; the Lagrangians meet cleanly where the representation of the manifold is regular and
conversely, and for the three-sphere they meet transversally in one point.
-/

namespace FarTopology.SkeinFloer.FramedLagrangiansSanity

open Set Topology Matrix.SpecialLinearGroup SplittingMarkingSanity
open scoped MatrixGroups

universe u

variable {Y : Type u} [TopologicalSpace Y] {g : ℕ} {U₀ U₁ : Set Y}

section Marked

variable (μ : SplittingMarking g U₀ U₁)

/-- The surface generators, read in the free group of the first handlebody. -/
noncomputable def fstLetter (s : Fin g ⊕ Fin g) : FreeGroup (Fin g) :=
  μ.fstIso (inclusionMap inter_subset_left μ.base (μ.surfaceGroup (PresentedGroup.of s)))

/-- The surface generators, read in the free group of the second handlebody. -/
noncomputable def sndLetter (s : Fin g ⊕ Fin g) : FreeGroup (Fin g) :=
  μ.sndIso (inclusionMap inter_subset_right μ.base (μ.surfaceGroup (PresentedGroup.of s)))

/-- The parametrisation of a Lagrangian by tuples in `SL₂(ℂ)`. -/
noncomputable def pullTuple (v : Fin g ⊕ Fin g → FreeGroup (Fin g)) (y : Fin g → SL(2, ℂ)) :
    SurfaceTuple g :=
  tupleArray fun s => FreeGroup.lift y (v s)

/-- The first Lagrangian is the image of the whole of `SL₂(ℂ)^g`. -/
theorem framedPair_fst_eq_range : μ.framedPair.fst = range (pullTuple (fstLetter μ)) :=
  μ.fst_eq_image.trans (range_comp _ _).symm

/-- The second Lagrangian is the image of the whole of `SL₂(ℂ)^g`. -/
theorem framedPair_snd_eq_range : μ.framedPair.snd = range (pullTuple (sndLetter μ)) :=
  μ.snd_eq_image.trans (range_comp _ _).symm

/-- Each Lagrangian of a splitting is a closed embedded copy of `SL₂(ℂ)^g`. -/
theorem isClosedEmbedding_pullTuple [T2Space Y] (h : Manifold3.IsHeegaardSplitting g U₀ U₁) :
    IsClosedEmbedding (pullTuple (fstLetter μ)) ∧
      IsClosedEmbedding (pullTuple (sndLetter μ)) :=
  ⟨isClosedEmbedding_tupleArray.comp (Splitting.isClosedEmbedding_pullback _
      (Splitting.closure_range_fst h μ.closure_range_generators μ.fstIso)),
    isClosedEmbedding_tupleArray.comp (Splitting.isClosedEmbedding_pullback _
      (Splitting.closure_range_snd h μ.closure_range_generators μ.sndIso))⟩

/-- The intersection of the Lagrangians of a splitting is the representation variety of the
manifold, a representation giving its values at the surface generators. -/
theorem framedPair_inter_eq [T2Space Y] (h : Manifold3.IsHeegaardSplitting g U₀ U₁) :
    μ.framedPair.fst ∩ μ.framedPair.snd =
      range fun (ρ : FundamentalGroup Y μ.base.1 →* SL(2, ℂ)) (s : Fin g ⊕ Fin g) =>
        ((ρ (Splitting.surfaceToSpace U₀ U₁ μ.base (μ.surfaceGroup (PresentedGroup.of s)))).1 :
          Fin 2 → Fin 2 → ℂ) := by
  let _ := CharacterVariety.repTopology (FundamentalGroup Y μ.base.1)
  obtain ⟨-, e, he⟩ := exists_homeomorph_intersection μ h
  ext x
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨ρ, hρ⟩ := e.surjective ⟨x, hx⟩
    exact ⟨ρ, funext fun s => (he ρ s).symm.trans (by rw [hρ]; rfl)⟩
  · rintro ⟨ρ, rfl⟩
    have h' : (e ρ).1 = fun s => ((ρ (Splitting.surfaceToSpace U₀ U₁ μ.base
        (μ.surfaceGroup (PresentedGroup.of s)))).1 : Fin 2 → Fin 2 → ℂ) := funext (he ρ)
    show (fun s => ((ρ (Splitting.surfaceToSpace U₀ U₁ μ.base
      (μ.surfaceGroup (PresentedGroup.of s)))).1 : Fin 2 → Fin 2 → ℂ)) ∈
        μ.framedPair.fst ∩ μ.framedPair.snd
    rw [← h']
    exact (e ρ).2

/-- In genus zero the intersection is the one point of the space of tuples. -/
theorem framedPair_inter_genus_zero {W₀ W₁ : Set Y} (μ : SplittingMarking 0 W₀ W₁) :
    μ.framedPair.fst ∩ μ.framedPair.snd = univ ∧ Subsingleton (SurfaceTuple 0) ∧
      μ.framedPair.halfDim = 0 := by
  refine ⟨eq_univ_of_forall fun x => ⟨?_, ?_⟩, inferInstance, rfl⟩
  · rw [framedPair_fst_eq_range]
    exact ⟨1, Subsingleton.elim _ _⟩
  · rw [framedPair_snd_eq_range]
    exact ⟨1, Subsingleton.elim _ _⟩

/-- The first words read back the parameters of the first Lagrangian. -/
theorem wordArray_fstWord (y : Fin g → SL(2, ℂ)) (j : Fin g) :
    wordArray (μ.fstWord j) (pullTuple (fstLetter μ) y) = (y j).1 := by
  have h : (FreeGroup.lift fun s => FreeGroup.lift y (fstLetter μ s)) =
      ((FreeGroup.lift y).comp μ.fstIso.toMonoidHom).comp
        (((inclusionMap inter_subset_left μ.base).comp μ.surfaceGroup.toMonoidHom).comp
          (surfaceClass g)) := FreeGroup.ext_hom _ _ fun s => FreeGroup.lift_apply_of.trans rfl
  have hb : μ.fstIso (inclusionMap inter_subset_left μ.base
      (μ.surfaceGroup (surfaceClass g (μ.fstWord j)))) = FreeGroup.of j :=
    (MulEquiv.symm_apply_eq _).2 (FreeGroup.lift_apply_of ..).symm
  rw [pullTuple, wordArray_tupleArray, h]
  show (FreeGroup.lift y (μ.fstIso (inclusionMap inter_subset_left μ.base
    (μ.surfaceGroup (surfaceClass g (μ.fstWord j)))))).1 = _
  rw [hb, FreeGroup.lift_apply_of]

/-- The second words read back the parameters of the second Lagrangian. -/
theorem wordArray_sndWord (y : Fin g → SL(2, ℂ)) (j : Fin g) :
    wordArray (μ.sndWord j) (pullTuple (sndLetter μ) y) = (y j).1 := by
  have h : (FreeGroup.lift fun s => FreeGroup.lift y (sndLetter μ s)) =
      ((FreeGroup.lift y).comp μ.sndIso.toMonoidHom).comp
        (((inclusionMap inter_subset_right μ.base).comp μ.surfaceGroup.toMonoidHom).comp
          (surfaceClass g)) := FreeGroup.ext_hom _ _ fun s => FreeGroup.lift_apply_of.trans rfl
  have hb : μ.sndIso (inclusionMap inter_subset_right μ.base
      (μ.surfaceGroup (surfaceClass g (μ.sndWord j)))) = FreeGroup.of j :=
    (MulEquiv.symm_apply_eq _).2 (FreeGroup.lift_apply_of ..).symm
  rw [pullTuple, wordArray_tupleArray, h]
  show (FreeGroup.lift y (μ.sndIso (inclusionMap inter_subset_right μ.base
    (μ.surfaceGroup (surfaceClass g (μ.sndWord j)))))).1 = _
  rw [hb, FreeGroup.lift_apply_of]

end Marked

section Frames

/-- Products of matrices and their adjugates along a word are differentiable where the
matrices are. -/
theorem differentiableAt_wordProd {κ E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : E → κ → Matrix (Fin 2) (Fin 2) ℂ) {x : E}
    (hF : ∀ k i j, DifferentiableAt ℂ (fun y => F y k i j) x) :
    ∀ (L : List (κ × Bool)) (i j : Fin 2), DifferentiableAt ℂ (fun y =>
      (L.map fun a => bif a.2 then F y a.1 else (F y a.1).adjugate).prod i j) x
  | [], i, j => by simp
  | (k, b) :: L, i, j => by
    have hL := differentiableAt_wordProd F hF L
    have ha : ∀ i j,
        DifferentiableAt ℂ (fun y => (bif b then F y k else (F y k).adjugate) i j) x := by
      intro i j
      cases b
      · fin_cases i <;> fin_cases j <;>
          simp [Matrix.adjugate_fin_two, hF]
      · simpa using hF k i j
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun l _ => (ha i l).mul (hL l j)

/-- Three one parameter families through the identity, with velocities `H`, `E`, `F`. -/
noncomputable def basicCurve (a : Fin 3) (t : ℂ) : SL(2, ℂ) :=
  ![⟨!![Complex.exp t, 0; 0, Complex.exp (-t)], by
      simp [Matrix.det_fin_two, ← Complex.exp_add]⟩,
    ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩,
    ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two]⟩] a

/-- The velocities of the three families. -/
def basicVelocity (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, -1], !![0, 1; 0, 0], !![0, 0; 1, 0]] a

theorem basicCurve_zero (a : Fin 3) : basicCurve a 0 = 1 := by
  apply Subtype.ext
  fin_cases a <;> simp [basicCurve, Matrix.one_fin_two]

theorem differentiable_basicCurve (a : Fin 3) (i j : Fin 2) :
    Differentiable ℂ fun t => (basicCurve a t).1 i j := by
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [basicCurve]; all_goals fun_prop

theorem hasDerivAt_basicCurve (a : Fin 3) (i j : Fin 2) :
    HasDerivAt (fun t => (basicCurve a t).1 i j) (basicVelocity a i j) 0 := by
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [basicCurve, basicVelocity, hasDerivAt_id', hasDerivAt_const]
  · simpa using Complex.hasDerivAt_exp (0 : ℂ)
  · simpa using ((hasDerivAt_id' (0 : ℂ)).neg).cexp

/-- **Frames of unit volume.**  If words read back the parameters of a parametrised set, then at
each of its points there are velocities of curves in it on which the form of the words is one. -/
theorem exists_frame (v : Fin g ⊕ Fin g → FreeGroup (Fin g))
    (w : Fin g → FreeGroup (Fin g ⊕ Fin g))
    (hvw : ∀ y j, wordArray (w j) (pullTuple v y) = (y j).1) (y : Fin g → SL(2, ℂ)) :
    ∃ e : Fin (g * 3) → SurfaceTuple g,
      (∀ r, ∃ c : ℂ → SurfaceTuple g, (∀ t, c t ∈ range (pullTuple v)) ∧
        c 0 = pullTuple v y ∧ HasDerivAt c (e r) 0) ∧
      wordVolume w (pullTuple v y) e = 1 := by
  let γ : Fin (g * 3) → ℂ → Fin g → SL(2, ℂ) := fun r t =>
    Function.update y (finProdFinEquiv.symm r).1
      (basicCurve (finProdFinEquiv.symm r).2 t * y (finProdFinEquiv.symm r).1)
  have hγ0 : ∀ r, γ r 0 = y := fun r => by simp [γ, basicCurve_zero]
  have hγd : ∀ r (k : Fin g) (i j : Fin 2), Differentiable ℂ fun t => (γ r t k).1 i j := by
    intro r k i j
    by_cases hk : k = (finProdFinEquiv.symm r).1
    · subst hk
      simp only [γ, Function.update_self, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
      exact Differentiable.fun_sum fun l _ => (differentiable_basicCurve _ i l).mul_const _
    · simp only [γ, Function.update_of_ne hk]
      exact differentiable_const _
  have hΓ : ∀ r, Differentiable ℂ fun t => pullTuple v (γ r t) := by
    intro r
    refine differentiable_pi.2 fun s => differentiable_pi.2 fun i => differentiable_pi.2 fun j => ?_
    have : Differentiable ℂ _ := fun t => differentiableAt_wordProd (fun t k => (γ r t k).1)
      (fun k i j => hγd r k i j t) (v s).toWord i j
    simpa [pullTuple, tupleArray, coe_freeGroup_lift] using this
  refine ⟨fun r => deriv (fun t => pullTuple v (γ r t)) 0, fun r =>
    ⟨_, fun t => ⟨_, rfl⟩, by simp only [hγ0], (hΓ r 0).hasDerivAt⟩, ?_⟩
  have key : ∀ r r', wordDeriv w (pullTuple v y) (deriv (fun t => pullTuple v (γ r t)) 0) r' =
      if r = r' then 1 else 0 := by
    intro r r'
    set j := (finProdFinEquiv.symm r').1
    have h1 := (((contDiff_wordArray (w j)).differentiable one_ne_zero) (pullTuple v y)).hasFDerivAt
    have h2 := h1.comp_hasDerivAt_of_eq (0 : ℂ) (hΓ r 0).hasDerivAt (by simp only [hγ0])
    have h3 : (wordArray (w j)) ∘ (fun t => pullTuple v (γ r t)) =
        fun t => ((γ r t j).1 : Fin 2 → Fin 2 → ℂ) := funext fun t => hvw _ _
    rw [h3] at h2
    simp only [wordDeriv, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.mulRight_apply, LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe]
    by_cases hj : (finProdFinEquiv.symm r).1 = j
    · have h4 : HasDerivAt (fun t => ((γ r t j).1 : Fin 2 → Fin 2 → ℂ))
          (fun i k => (basicVelocity (finProdFinEquiv.symm r).2 * (y j).1) i k) 0 := by
        refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun k => ?_
        simp only [γ, hj, Function.update_self, Matrix.SpecialLinearGroup.coe_mul,
          Matrix.mul_apply]
        exact HasDerivAt.fun_sum fun l _ => (hasDerivAt_basicCurve _ i l).mul_const _
      rw [h2.unique h4, hvw]
      show tracelessCoord (basicVelocity _ * (y j).1 * (y j).1.adjugate) _ = _
      rw [Matrix.mul_assoc, Matrix.mul_adjugate, (y j).2, one_smul, Matrix.mul_one]
      obtain ⟨⟨j₁, a₁⟩, rfl⟩ := finProdFinEquiv.surjective r
      obtain ⟨⟨j₂, a₂⟩, rfl⟩ := finProdFinEquiv.surjective r'
      simp only [j, Equiv.symm_apply_apply] at hj ⊢
      subst hj
      simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, true_and]
      fin_cases a₁ <;> fin_cases a₂ <;> simp [tracelessCoord, basicVelocity]
    · have h4 : HasDerivAt (fun t => ((γ r t j).1 : Fin 2 → Fin 2 → ℂ))
          (0 : Fin 2 → Fin 2 → ℂ) 0 := by
        refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun k => ?_
        simp only [γ, Function.update_of_ne (Ne.symm hj)]
        exact hasDerivAt_const (0 : ℂ) _
      rw [h2.unique h4, if_neg fun h : r = r' => hj (by subst h; rfl)]
      show tracelessCoord ((0 : Matrix (Fin 2) (Fin 2) ℂ) * _) _ = (0 : ℂ)
      rw [zero_mul, map_zero]
      rfl
  show Matrix.det (Matrix.of fun r => wordDeriv w (pullTuple v y)
    (deriv (fun t => pullTuple v (γ r t)) 0)) = 1
  rw [← Matrix.det_one (R := ℂ) (n := Fin (g * 3))]
  congr 1
  ext r r'
  rw [Matrix.of_apply, key, Matrix.one_apply]

/-- At each point of the first Lagrangian, velocities of curves in it have unit volume for its
form: the form is nowhere zero on it. -/
theorem exists_frame_fstVolume (μ : SplittingMarking g U₀ U₁) {x : SurfaceTuple g}
    (hx : x ∈ μ.framedPair.fst) :
    ∃ e : Fin (g * 3) → SurfaceTuple g,
      (∀ r, ∃ c : ℂ → SurfaceTuple g, (∀ t, c t ∈ μ.framedPair.fst) ∧ c 0 = x ∧
        HasDerivAt c (e r) 0) ∧
      μ.framedPair.fstVolume x e = 1 := by
  rw [framedPair_fst_eq_range] at hx ⊢
  obtain ⟨y, rfl⟩ := hx
  exact exists_frame _ _ (wordArray_fstWord μ) y

/-- At each point of the second Lagrangian, velocities of curves in it have unit volume for its
form. -/
theorem exists_frame_sndVolume (μ : SplittingMarking g U₀ U₁) {x : SurfaceTuple g}
    (hx : x ∈ μ.framedPair.snd) :
    ∃ e : Fin (g * 3) → SurfaceTuple g,
      (∀ r, ∃ c : ℂ → SurfaceTuple g, (∀ t, c t ∈ μ.framedPair.snd) ∧ c 0 = x ∧
        HasDerivAt c (e r) 0) ∧
      μ.framedPair.sndVolume x e = 1 := by
  rw [framedPair_snd_eq_range] at hx ⊢
  obtain ⟨y, rfl⟩ := hx
  exact exists_frame _ _ (wordArray_sndWord μ) y

/-- Two curves through a point of a parametrised set are the axes of a differentiable surface in
it. -/
theorem exists_surface_of_curves (v : Fin g ⊕ Fin g → FreeGroup (Fin g))
    (w : Fin g → FreeGroup (Fin g ⊕ Fin g))
    (hvw : ∀ y j, wordArray (w j) (pullTuple v y) = (y j).1) {c₁ c₂ : ℂ → SurfaceTuple g}
    {a b : SurfaceTuple g} (h₁ : ∀ t, c₁ t ∈ range (pullTuple v))
    (h₂ : ∀ t, c₂ t ∈ range (pullTuple v)) (d₁ : HasDerivAt c₁ a 0) (d₂ : HasDerivAt c₂ b 0)
    (h0 : c₁ 0 = c₂ 0) :
    ∃ σ : ℂ × ℂ → SurfaceTuple g, DifferentiableAt ℂ σ 0 ∧ (∀ p, σ p ∈ range (pullTuple v)) ∧
      σ 0 = c₁ 0 ∧ fderiv ℂ σ 0 (1, 0) = a ∧ fderiv ℂ σ 0 (0, 1) = b := by
  choose y₁ hy₁ using h₁
  choose y₂ hy₂ using h₂
  have hy : y₁ 0 = y₂ 0 := funext fun j => Subtype.ext (by
    rw [← hvw (y₁ 0) j, ← hvw (y₂ 0) j, hy₁, hy₂, h0])
  have hd : ∀ (c : ℂ → SurfaceTuple g) (y : ℂ → Fin g → SL(2, ℂ)) (e : SurfaceTuple g),
      (∀ t, pullTuple v (y t) = c t) → HasDerivAt c e 0 →
      ∀ j i k, DifferentiableAt ℂ (fun t => (y t j).1 i k) 0 := fun c y e hyc hc j i k => by
    have h := (((contDiff_wordArray (w j)).differentiable one_ne_zero) _).comp 0 hc.differentiableAt
    have e' : (wordArray (w j)) ∘ c = fun t => ((y t j).1 : Fin 2 → Fin 2 → ℂ) :=
      funext fun t => by rw [Function.comp_apply, ← hyc, hvw]
    rw [e'] at h
    exact differentiableAt_pi.1 (differentiableAt_pi.1 h i) k
  let σ : ℂ × ℂ → SurfaceTuple g := fun p =>
    pullTuple v fun j => y₁ p.1 j * ((y₁ 0 j)⁻¹ * y₂ p.2 j)
  have hσ : DifferentiableAt ℂ σ 0 := by
    refine differentiableAt_pi.2 fun s => differentiableAt_pi.2 fun i =>
      differentiableAt_pi.2 fun k => ?_
    have h := differentiableAt_wordProd
      (fun (p : ℂ × ℂ) j => (y₁ p.1 j * ((y₁ 0 j)⁻¹ * y₂ p.2 j)).1) (x := 0) (fun j i k => by
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
        exact DifferentiableAt.fun_sum fun l _ =>
          (DifferentiableAt.comp (f := Prod.fst) (g := fun t : ℂ => (y₁ t j).1 i l) (0 : ℂ × ℂ)
            (hd c₁ y₁ a hy₁ d₁ j i l) differentiableAt_fst).mul
          (DifferentiableAt.fun_sum fun m _ => (differentiableAt_const _).mul
            (DifferentiableAt.comp (f := Prod.snd) (g := fun t : ℂ => (y₂ t j).1 m k) (0 : ℂ × ℂ)
              (hd c₂ y₂ b hy₂ d₂ j m k) differentiableAt_snd))) (v s).toWord i k
    simpa [σ, pullTuple, tupleArray, coe_freeGroup_lift] using h
  have e₁ : (fun t => σ (t, 0)) = c₁ := funext fun t => by
    simp only [σ, hy, inv_mul_cancel, mul_one]
    exact hy₁ t
  have e₂ : (fun t => σ (0, t)) = c₂ := funext fun t => by
    simp only [σ, mul_inv_cancel_left]
    exact hy₂ t
  refine ⟨σ, hσ, fun p => ⟨_, rfl⟩, congrFun e₁ 0, ?_, ?_⟩
  · have h := hσ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)
      ((hasDerivAt_id' (0 : ℂ)).prodMk (hasDerivAt_const (0 : ℂ) (0 : ℂ))) rfl
    rw [Function.comp_def, e₁] at h
    exact h.unique d₁
  · have h := hσ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)
      ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).prodMk (hasDerivAt_id' (0 : ℂ))) rfl
    rw [Function.comp_def, e₂] at h
    exact h.unique d₂

/-- The form vanishes on velocities of two curves through a point of the first Lagrangian. -/
theorem framedPair_form_eq_zero_fst (μ : SplittingMarking g U₀ U₁) {c₁ c₂ : ℂ → SurfaceTuple g}
    {a b : SurfaceTuple g} (h₁ : ∀ t, c₁ t ∈ μ.framedPair.fst) (h₂ : ∀ t, c₂ t ∈ μ.framedPair.fst)
    (d₁ : HasDerivAt c₁ a 0) (d₂ : HasDerivAt c₂ b 0) (h0 : c₁ 0 = c₂ 0) :
    μ.framedPair.form (c₁ 0) a b = 0 := by
  simp only [framedPair_fst_eq_range] at h₁ h₂
  obtain ⟨σ, hσ, hmem, h00, rfl, rfl⟩ :=
    exists_surface_of_curves _ _ (wordArray_fstWord μ) h₁ h₂ d₁ d₂ h0
  have hι : Function.Surjective
      ((inclusionMap inter_subset_left μ.base).comp μ.surfaceGroup.toMonoidHom) := fun x => by
    obtain ⟨z, hz⟩ := μ.fst_basis.surjective x
    exact ⟨surfaceClass g (FreeGroup.lift μ.fstWord z), (DFunLike.congr_fun (FreeGroup.ext_hom
      ((((inclusionMap inter_subset_left μ.base).comp μ.surfaceGroup.toMonoidHom).comp
        (surfaceClass g)).comp (FreeGroup.lift μ.fstWord)) _ fun j => by simp) z).trans hz⟩
  show twistedSurfaceForm stabilise (c₁ 0) _ _ = 0
  rw [← h00]
  exact twistedSurfaceForm_eq_zero_of_factoring μ.fstIso _ hι hσ
    (Filter.Eventually.of_forall fun p =>
      (Set.ext_iff.1 (framedPair_fst_eq_range μ) _).2 (hmem p)) _ _

/-- The form vanishes on velocities of two curves through a point of the second Lagrangian. -/
theorem framedPair_form_eq_zero_snd (μ : SplittingMarking g U₀ U₁) {c₁ c₂ : ℂ → SurfaceTuple g}
    {a b : SurfaceTuple g} (h₁ : ∀ t, c₁ t ∈ μ.framedPair.snd) (h₂ : ∀ t, c₂ t ∈ μ.framedPair.snd)
    (d₁ : HasDerivAt c₁ a 0) (d₂ : HasDerivAt c₂ b 0) (h0 : c₁ 0 = c₂ 0) :
    μ.framedPair.form (c₁ 0) a b = 0 := by
  simp only [framedPair_snd_eq_range] at h₁ h₂
  obtain ⟨σ, hσ, hmem, h00, rfl, rfl⟩ :=
    exists_surface_of_curves _ _ (wordArray_sndWord μ) h₁ h₂ d₁ d₂ h0
  have hι : Function.Surjective
      ((inclusionMap inter_subset_right μ.base).comp μ.surfaceGroup.toMonoidHom) := fun x => by
    obtain ⟨z, hz⟩ := μ.snd_basis.surjective x
    exact ⟨surfaceClass g (FreeGroup.lift μ.sndWord z), (DFunLike.congr_fun (FreeGroup.ext_hom
      ((((inclusionMap inter_subset_right μ.base).comp μ.surfaceGroup.toMonoidHom).comp
        (surfaceClass g)).comp (FreeGroup.lift μ.sndWord)) _ fun j => by simp) z).trans hz⟩
  show twistedSurfaceForm stabilise (c₁ 0) _ _ = 0
  rw [← h00]
  exact twistedSurfaceForm_eq_zero_of_factoring μ.sndIso _ hι hσ
    (Filter.Eventually.of_forall fun p =>
      (Set.ext_iff.1 (framedPair_snd_eq_range μ) _).2 (hmem p)) _ _

/-- Other free bases multiply the volume form of the first Lagrangian by a non-zero constant. -/
theorem fstVolume_change_basis (μ : SplittingMarking g U₀ U₁)
    (w : Fin g → FreeGroup (Fin g ⊕ Fin g))
    (hw : Function.Bijective (FreeGroup.lift fun j =>
      inclusionMap inter_subset_left μ.base (μ.surfaceGroup (surfaceClass g (w j))))) :
    ∃ k : ℂ, k ≠ 0 ∧ ∀ (x : SurfaceTuple g) (e : Fin (g * 3) → SurfaceTuple g),
      (∀ r, ∃ c : ℂ → SurfaceTuple g, (∀ t, c t ∈ μ.framedPair.fst) ∧ c 0 = x ∧
        HasDerivAt c (e r) 0) →
      ({ μ with fstWord := w, fst_basis := hw } : SplittingMarking g U₀ U₁).framedPair.fstVolume
        x e = k * μ.framedPair.fstVolume x e := by
  obtain ⟨k, hk0, hk⟩ := exists_wordVolume_eq_const_mul
    ((inclusionMap inter_subset_left μ.base).comp μ.surfaceGroup.toMonoidHom) μ.fstWord w
    μ.fst_basis hw
  refine ⟨k, hk0, fun x e he => ?_⟩
  choose c hc hc0 hcd using he
  choose ρ hρ using fun r => exists_dualRep_of_hasDerivAt _ μ.fstWord μ.fst_basis (hcd r)
    (Filter.Eventually.of_forall (hc r))
  exact hk x e ρ fun r s i j => by rw [hρ r s i j, hc0 r]

/-- Other free bases multiply the volume form of the second Lagrangian by a non-zero constant. -/
theorem sndVolume_change_basis (μ : SplittingMarking g U₀ U₁)
    (w : Fin g → FreeGroup (Fin g ⊕ Fin g))
    (hw : Function.Bijective (FreeGroup.lift fun j =>
      inclusionMap inter_subset_right μ.base (μ.surfaceGroup (surfaceClass g (w j))))) :
    ∃ k : ℂ, k ≠ 0 ∧ ∀ (x : SurfaceTuple g) (e : Fin (g * 3) → SurfaceTuple g),
      (∀ r, ∃ c : ℂ → SurfaceTuple g, (∀ t, c t ∈ μ.framedPair.snd) ∧ c 0 = x ∧
        HasDerivAt c (e r) 0) →
      ({ μ with sndWord := w, snd_basis := hw } : SplittingMarking g U₀ U₁).framedPair.sndVolume
        x e = k * μ.framedPair.sndVolume x e := by
  obtain ⟨k, hk0, hk⟩ := exists_wordVolume_eq_const_mul
    ((inclusionMap inter_subset_right μ.base).comp μ.surfaceGroup.toMonoidHom) μ.sndWord w
    μ.snd_basis hw
  refine ⟨k, hk0, fun x e he => ?_⟩
  choose c hc hc0 hcd using he
  choose ρ hρ using fun r => exists_dualRep_of_hasDerivAt _ μ.sndWord μ.snd_basis (hcd r)
    (Filter.Eventually.of_forall (hc r))
  exact hk x e ρ fun r s i j => by rw [hρ r s i j, hc0 r]

end Frames

section Clifford

/-- The genus one splitting of the three-sphere has a marking whose first word is trivial in the
group of the second solid torus. -/
theorem clifford_exists_marking_killed :
    ∃ μ : SplittingMarking 1
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖},
      ∀ j, inclusionMap inter_subset_right μ.base
        (μ.surfaceGroup (surfaceClass 1 (μ.fstWord j))) = 1 := by
  obtain ⟨x, γ, hb, hk⟩ := Splitting.exists_clifford_meridian
  obtain ⟨⟨x₀, σ, v, w', hv, hw'⟩, hμ⟩ :=
    exists_marking Manifold3.isHeegaardSplitting_clifford x
  obtain rfl : x₀ = x := hμ
  obtain ⟨w, hw⟩ := (σ.surjective.comp (PresentedGroup.mk_surjective _)) γ
  replace hw : σ (surfaceClass 1 w) = γ := hw
  exact ⟨⟨x₀, σ, fun _ => w, w', hw ▸ hb, hw'⟩, fun _ => hw ▸ hk⟩

/-- The genus one splitting of the three-sphere: the Lagrangians differ, as a loop which is
essential in the first solid torus dies in the second. -/
theorem clifford_exists_mem_fst_notMem_snd :
    ∃ (μ : SplittingMarking 1
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖})
      (x : SurfaceTuple 1), x ∈ μ.framedPair.fst ∧ x ∉ μ.framedPair.snd := by
  obtain ⟨μ, hμ⟩ := clifford_exists_marking_killed
  let T : SL(2, ℂ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) ModularGroup.T
  refine ⟨μ, pullTuple (fstLetter μ) fun _ => T,
    (framedPair_fst_eq_range μ).symm ▸ ⟨_, rfl⟩, fun hs => ?_⟩
  obtain ⟨-, ρ, hρ⟩ := hs
  have h : pullTuple (fstLetter μ) (fun _ => T) = tupleArray fun s =>
      ρ (inclusionMap inter_subset_right μ.base (μ.surfaceGroup (PresentedGroup.of s))) :=
    funext fun s => hρ s
  have h1 := congrArg (wordArray (μ.fstWord 0)) h
  rw [wordArray_fstWord, wordArray_tupleArray] at h1
  have h2 : (FreeGroup.lift fun s => ρ (inclusionMap inter_subset_right μ.base
      (μ.surfaceGroup (PresentedGroup.of s)))) = (ρ.comp ((inclusionMap inter_subset_right
        μ.base).comp μ.surfaceGroup.toMonoidHom)).comp (surfaceClass 1) :=
    FreeGroup.ext_hom _ _ fun s => FreeGroup.lift_apply_of.trans rfl
  rw [h2] at h1
  replace h1 : T.1 = (ρ (inclusionMap inter_subset_right μ.base
      (μ.surfaceGroup (surfaceClass 1 (μ.fstWord 0))))).1 := h1
  rw [hμ, map_one] at h1
  simpa [T, ModularGroup.coe_T] using congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 0 1) h1

/-- For the genus one splitting of the three-sphere the form at the trivial representation has
value `2` on the diagonal velocities of the two generators, not `-2`. -/
theorem clifford_exists_form_value_two :
    ∃ μ : SplittingMarking 1
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖},
      μ.framedPair.form (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ))
        (Sum.elim (fun _ => !![1, 0; 0, -1]) 0) (Sum.elim 0 fun _ => !![1, 0; 0, -1]) = 2 := by
  obtain ⟨μ, -⟩ := clifford_exists_marking_killed
  exact ⟨μ, TwistedSurfaceTests.twistedSurfaceForm_trivial_value⟩

/-- For some marking of the genus one splitting of the three-sphere and some point of the first
Lagrangian, some frame has volume one. -/
theorem clifford_exists_volume_one :
    ∃ (μ : SplittingMarking 1
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖})
      (x : SurfaceTuple 1) (e : Fin (1 * 3) → SurfaceTuple 1),
      μ.framedPair.fstVolume x e = 1 := by
  obtain ⟨μ, x, hx, -⟩ := clifford_exists_mem_fst_notMem_snd
  obtain ⟨e, -, he⟩ := exists_frame_fstVolume μ hx
  exact ⟨μ, x, e, he⟩

end Clifford

section Equations

/-- With generators whose `a_i` die in the first handlebody and whose `b_i` give its free basis,
the first Lagrangian is cut out by the equations `A_i = 1`. -/
theorem framedPair_fst_eq_standard (μ : SplittingMarking g U₀ U₁)
    (ha : ∀ i, inclusionMap inter_subset_left μ.base
      (μ.surfaceGroup (PresentedGroup.of (Sum.inl i))) = 1)
    (hb : ∀ i, μ.fstWord i = FreeGroup.of (Sum.inr i)) :
    μ.framedPair.fst = {x | (∀ s, (matrixAt x s).det = 1) ∧ ∀ i, matrixAt x (Sum.inl i) = 1} := by
  have hl : ∀ i, fstLetter μ (Sum.inl i) = 1 := fun i => by rw [fstLetter, ha, map_one]
  have hr : ∀ i, fstLetter μ (Sum.inr i) = FreeGroup.of i := fun i =>
    (MulEquiv.ofBijective _ μ.fst_basis).symm_apply_eq.2 (by
      simp [hb, surfaceClass, PresentedGroup.of])
  rw [framedPair_fst_eq_range]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨fun s => (FreeGroup.lift y (fstLetter μ s)).2, fun i => ?_⟩
    show (FreeGroup.lift y (fstLetter μ (Sum.inl i))).1 = 1
    simp [hl]
  · rintro ⟨hd, h1⟩
    let y : Fin g → SL(2, ℂ) := fun i => ⟨matrixAt x (Sum.inr i), hd _⟩
    refine ⟨y, funext fun s => Matrix.of.injective ?_⟩
    show (FreeGroup.lift y (fstLetter μ s)).1 = matrixAt x s
    rcases s with i | i
    · simp [hl, h1]
    · rw [hr, FreeGroup.lift_apply_of]

/-- The source's description holds for a marking of the genus one splitting of the three-sphere:
its first Lagrangian is `A = 1`. -/
theorem clifford_exists_fst_eq_standard :
    ∃ μ : SplittingMarking 1
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖},
      μ.framedPair.fst =
        {x | (∀ s, (matrixAt x s).det = 1) ∧ ∀ i, matrixAt x (Sum.inl i) = 1} := by
  obtain ⟨μ, ha, -, hb, -⟩ := SplittingMarkingSanity.exists_standard_marking_clifford
  exact ⟨μ, framedPair_fst_eq_standard μ ha hb⟩

/-- The first Lagrangian is Lagrangian: among the tangent vectors of the tuples of determinant
one, its tangent vectors are those orthogonal to all of them. -/
theorem framedPair_fst_tangent_eq_orthogonal (μ : SplittingMarking g U₀ U₁) {x : SurfaceTuple g}
    (hx : x ∈ μ.framedPair.fst) (δ : SurfaceTuple g) :
    δ ∈ tangentConeAt ℂ μ.framedPair.fst x ↔
      (∀ s, ((matrixAt x s).adjugate * matrixAt δ s).trace = 0) ∧
        ∀ η ∈ tangentConeAt ℂ μ.framedPair.fst x, μ.framedPair.form x η δ = 0 := by
  have hv := μ.lift_fstImage_surfaceRelator
  have hw := μ.lift_fstImage_fstWord
  have hdet : ∀ s, (matrixAt x s).det = 1 := hx.1.1
  rw [μ.fst_eq_wordImage] at hx ⊢
  rw [tangentConeAt_wordImage hw hx]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨fun s => ?_, ?_⟩
    · have e := leftTangent_apply (y := x) (wordTangent μ.fstImage μ.fstWord x a) s
      change ((matrixAt x s).adjugate *
        Matrix.of (leftTangent x (wordTangent μ.fstImage μ.fstWord x a) s)).trace = 0
      rw [e, ← Matrix.mul_assoc, show Matrix.of (x s) = matrixAt x s from rfl,
        Matrix.adjugate_mul, hdet s, one_smul, Matrix.one_mul, trace_tracelessArray]
    · rintro _ ⟨b, rfl⟩
      exact twistedSurfaceForm_wordFrame hv hw hx b a
  · rintro ⟨ht, hη⟩
    rw [← leftTangent_leftCoord (y := x) hdet ht] at hη ⊢
    exact leftTangent_mem_range_wordFrame hv hw hx fun a => hη _ ⟨a, rfl⟩

/-- The second Lagrangian is Lagrangian in the same way. -/
theorem framedPair_snd_tangent_eq_orthogonal (μ : SplittingMarking g U₀ U₁) {x : SurfaceTuple g}
    (hx : x ∈ μ.framedPair.snd) (δ : SurfaceTuple g) :
    δ ∈ tangentConeAt ℂ μ.framedPair.snd x ↔
      (∀ s, ((matrixAt x s).adjugate * matrixAt δ s).trace = 0) ∧
        ∀ η ∈ tangentConeAt ℂ μ.framedPair.snd x, μ.framedPair.form x η δ = 0 := by
  have hv := μ.lift_sndImage_surfaceRelator
  have hw := μ.lift_sndImage_sndWord
  have hdet : ∀ s, (matrixAt x s).det = 1 := hx.1.1
  rw [μ.snd_eq_wordImage] at hx ⊢
  rw [tangentConeAt_wordImage hw hx]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨fun s => ?_, ?_⟩
    · have e := leftTangent_apply (y := x) (wordTangent μ.sndImage μ.sndWord x a) s
      change ((matrixAt x s).adjugate *
        Matrix.of (leftTangent x (wordTangent μ.sndImage μ.sndWord x a) s)).trace = 0
      rw [e, ← Matrix.mul_assoc, show Matrix.of (x s) = matrixAt x s from rfl,
        Matrix.adjugate_mul, hdet s, one_smul, Matrix.one_mul, trace_tracelessArray]
    · rintro _ ⟨b, rfl⟩
      exact twistedSurfaceForm_wordFrame hv hw hx b a
  · rintro ⟨ht, hη⟩
    rw [← leftTangent_leftCoord (y := x) hdet ht] at hη ⊢
    exact leftTangent_mem_range_wordFrame hv hw hx fun a => hη _ ⟨a, rfl⟩

/-- The ambient manifold contains every representation of the surface group, whether it extends
to a handlebody or not. -/
theorem mem_framedPair_ambient (μ : SplittingMarking g U₀ U₁) {x : SurfaceTuple g}
    (hd : ∀ s, (matrixAt x s).det = 1) (hC : commutatorProduct x = 1) :
    x ∈ μ.framedPair.ambient :=
  ⟨hd, hC ▸ one_mem_sliceDomain⟩

/-- A point of the ambient chart, completed by its last pair, is a twisted representation of the
stabilised surface, and a representation of the surface is completed by the anticommuting pair. -/
theorem framedPair_ambient_completed (μ : SplittingMarking g U₀ U₁) {x : SurfaceTuple g}
    (hx : x ∈ μ.framedPair.ambient) :
    commutatorProduct (stabilise x) = -1 ∧ (commutatorProduct x = 1 →
      matrixAt (stabilise x) (Sum.inl (Fin.last g)) = pairFst ∧
        matrixAt (stabilise x) (Sum.inr (Fin.last g)) = pairSnd) :=
  ⟨(stabilise_mem_twistedRepresentations hx.1 hx.2).2, fun hC => by
    simp [matrixAt, stabilise, hC, TwistedSurfaceTests.slice_one]⟩

/-- The ambient manifold is a chart of the twisted character variety of the stabilised surface
holding both Lagrangians: conjugate completions of two of its points come from one point, both
Lagrangians lie in it, and at their points every tangent vector of the twisted representations is,
in exactly one way, that of a velocity in the chart plus an infinitesimal conjugation. -/
theorem framedPair_ambient_isChart (μ : SplittingMarking g U₀ U₁) :
    (∀ x ∈ μ.framedPair.ambient, ∀ y ∈ μ.framedPair.ambient,
      ∀ K : Matrix (Fin 2) (Fin 2) ℂ, K.det = 1 →
        (∀ s, matrixAt (stabilise y) s = K * matrixAt (stabilise x) s * K.adjugate) → x = y) ∧
    ∀ x ∈ μ.framedPair.fst ∪ μ.framedPair.snd, x ∈ μ.framedPair.ambient ∧
      ∀ u : TwistedSurfaceTests.Gen g → Matrix (Fin 2) (Fin 2) ℂ,
        (∀ s, ((TwistedSurfaceTests.stabilised x s).adjugate * u s).trace = 0) →
        TwistedSurfaceTests.wordVariation (TwistedSurfaceTests.stabilised x) u
          (TwistedSurfaceTests.relatorWord g) = 0 →
        ∃! p : SurfaceTuple g × Matrix (Fin 2) (Fin 2) ℂ,
          (∀ s, ((matrixAt x s).adjugate * matrixAt p.1 s).trace = 0) ∧ p.2.trace = 0 ∧
          ∀ s, u s = TwistedSurfaceTests.stabilisedVariation x p.1 s +
            (p.2 * TwistedSurfaceTests.stabilised x s -
              TwistedSurfaceTests.stabilised x s * p.2) := by
  constructor
  · intro x hx y hy K hK h
    refine TwistedSurfaceTests.slice_injective x y hx hy K hK (fun s => ?_) ?_ ?_
    · rcases s with i | i
      · simpa [matrixAt, stabilise] using h (Sum.inl i.castSucc)
      · simpa [matrixAt, stabilise] using h (Sum.inr i.castSucc)
    · simpa [matrixAt, stabilise] using h (Sum.inl (Fin.last g))
    · simpa [matrixAt, stabilise] using h (Sum.inr (Fin.last g))
  · intro x hx
    have hmem : x ∈ μ.framedPair.ambient :=
      hx.elim (fun h => μ.framedPair.fst_subset h) fun h => μ.framedPair.snd_subset h
    have hC : commutatorProduct x = 1 := by
      rcases hx with h | h
      · rw [μ.fst_eq_wordImage] at h
        obtain ⟨hd, he⟩ := det_wordMap_of_mem μ.lift_fstImage_fstWord h
        exact he ▸ commutatorProduct_wordMap μ.lift_fstImage_surfaceRelator hd
      · rw [μ.snd_eq_wordImage] at h
        obtain ⟨hd, he⟩ := det_wordMap_of_mem μ.lift_sndImage_sndWord h
        exact he ▸ commutatorProduct_wordMap μ.lift_sndImage_surfaceRelator hd
    exact ⟨hmem, fun u hu hr =>
      TwistedSurfaceTests.existsUnique_slice_add_conj x (hmem.1) hC
        u hu hr⟩

/-- At the trivial representation of the torus the form of the pair takes the value `2` on the
diagonal velocities of the two generators: it is the form of Atiyah–Bott and Goldman, with its
sign. -/
theorem framedPair_form_trivial_value {W₀ W₁ : Set Y} (μ : SplittingMarking 1 W₀ W₁) :
    μ.framedPair.form (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ))
      (Sum.elim (fun _ => !![1, 0; 0, -1]) 0) (Sum.elim 0 fun _ => !![1, 0; 0, -1]) = 2 :=
  TwistedSurfaceTests.twistedSurfaceForm_trivial_value

end Equations

section LensSpace

open scoped Manifold ContDiff

/-- For a genus one splitting of real projective space, the lens space `L(2, 1)`, the two
Lagrangians of every marking meet in more than one point: there is a nontrivial representation. -/
theorem exists_inter_nontrivial_lensSpace_two :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (U₀ U₁ : Set Y),
      Manifold3.IsHeegaardSplitting 1 U₀ U₁ ∧ Nonempty (SplittingMarking 1 U₀ U₁) ∧
        ∀ μ : SplittingMarking 1 U₀ U₁, (μ.framedPair.fst ∩ μ.framedPair.snd).Nontrivial := by
  obtain ⟨cs, hM, hloc⟩ :=
    Manifold3.LensSpace.exists_chartedSpace_isManifold_smooth 2 two_pos 1 isCoprime_one_right
  have hπ : @Manifold3.IsLensSpaceProjection _ _ _ _ _ (𝓡 3) (Manifold3.LensSpace 2 1) _ cs hM 2 1
      (Manifold3.LensSpace.mk 2 1) := ⟨hloc, Quotient.mk_surjective, fun _ _ => Iff.rfl⟩
  have := hπ.t2Space two_pos
  have h := hπ.isHeegaardSplitting two_pos
  refine ⟨Manifold3.LensSpace 2 1, inferInstance, this, _, _, h, ?_, fun μ => ?_⟩
  · let x := Manifold3.ComplexSphere.arc (Real.pi / 4)
    have hx : ‖x.1 0‖ = ‖x.1 1‖ := by
      simp [x, Manifold3.ComplexSphere.arc, Manifold3.ComplexSphere.mk, Real.sin_pi_div_four,
        Real.cos_pi_div_four]
    exact ⟨(exists_marking h
      ⟨_, ⟨x, hx.ge, rfl⟩, ⟨x, hx.le, rfl⟩⟩).choose⟩
  · obtain ⟨e⟩ := hπ.nonempty_fundamentalGroup_mulEquiv two_pos μ.base.1
    let χ₀ : Multiplicative (ZMod 2) →* SL(2, ℂ) :=
      { toFun := fun z => if z = 1 then 1 else -1
        map_one' := if_pos rfl
        map_mul' := fun a b => by
          have h2 : ∀ c : Multiplicative (ZMod 2), c = 1 ∨ c = Multiplicative.ofAdd 1 := by decide
          rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl <;>
            simp [← ofAdd_add, show (1 : ZMod 2) + 1 = 0 from rfl] }
    let χ := χ₀.comp e.toMonoidHom
    rw [framedPair_inter_eq μ h]
    refine ⟨_, ⟨1, rfl⟩, _, ⟨χ, rfl⟩, fun heq => ?_⟩
    have hχ : χ = 1 := MonoidHom.eq_of_eqOn_dense
      (Splitting.closure_range_surfaceToSpace h μ.closure_range_generators) <| by
        rintro _ ⟨s, rfl⟩
        exact (Subtype.ext (congrFun heq s)).symm
    have hγ := DFunLike.congr_fun hχ (e.symm (Multiplicative.ofAdd 1))
    simp only [χ, χ₀, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      e.apply_symm_apply, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.one_apply] at hγ
    rw [if_neg (by decide)] at hγ
    have := congrArg (fun A : SL(2, ℂ) => A.1 0 0) hγ
    norm_num at this

end LensSpace

section Clean

open TrivSqZeroExt
open scoped DualNumber

/-- The Lagrangians of the genus one splitting of the three-sphere meet in the trivial tuple
alone, their tangent spaces meet in zero and the intersection is clean of dimension zero. -/
theorem clifford_transversal (μ : SplittingMarking 1
    {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}
    {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) :
    μ.framedPair.fst ∩ μ.framedPair.snd = {fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)} ∧
      tangentConeAt ℂ μ.framedPair.fst (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∩
        tangentConeAt ℂ μ.framedPair.snd (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = {0} ∧
      IsCleanAt μ.framedPair 0 fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  transversal_framedPair_clifford μ

/-- At a representation of the manifold all of whose first-order deformations are conjugations
the Lagrangians meet cleanly, in the dimension of the orbit. -/
theorem framedPair_clean_of_regular [T2Space Y] (h : Manifold3.IsHeegaardSplitting g U₀ U₁)
    (μ : SplittingMarking g U₀ U₁) (η : FundamentalGroup Y μ.base.1 →* SL(2, ℂ))
    (hrig : ∀ σ : FundamentalGroup Y μ.base.1 →* SL(2, ℂ[ε]),
      (∀ γ, (σ γ).1.map fst = (η γ).1) →
        ∃ A : Matrix (Fin 2) (Fin 2) ℂ, ∀ γ, (σ γ).1.map snd = A * (η γ).1 - (η γ).1 * A)
    {x : SurfaceTuple g} (hx : ∀ s, matrixAt x s = (η (μ.spaceGenerator s)).1) :
    IsCleanAt μ.framedPair
      (Module.finrank ℂ (LinearMap.range (commutatorMap η))) x :=
  isCleanAt_framedPair h μ η hrig hx

/-- Conversely, at a point of clean intersection every first-order deformation of the
representation is tangent to the intersection. -/
theorem framedPair_regular_of_clean [T2Space Y] (μ : SplittingMarking g U₀ U₁) {n : ℕ}
    {x δ : SurfaceTuple g} (hc : IsCleanAt μ.framedPair n x)
    (σ : FundamentalGroup Y μ.base.1 →* SL(2, ℂ[ε]))
    (hx : ∀ s, matrixAt x s = (σ (μ.spaceGenerator s)).1.map fst)
    (hδ : ∀ s, matrixAt δ s = (σ (μ.spaceGenerator s)).1.map snd) :
    δ ∈ tangentConeAt ℂ (μ.framedPair.fst ∩ μ.framedPair.snd) x :=
  mem_tangentConeAt_inter_of_isCleanAt μ hc σ hx hδ

end Clean

end FarTopology.SkeinFloer.FramedLagrangiansSanity
