import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.DiagonalLoop.Collar
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.Generation
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.RaisedLoops
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.SlopeModule

/-!
# Reduction of the handlebody module by a slope curve

The opposite of a triangle of slope curves is one for the inverse parameter. The curves of the
four-punctured sphere act on the skein module of the upper handlebody, over the algebra of the
two meridians, as in the model, so a curve of height `b` that acts as a scalar modulo a submodule
reduces the module to the first `b` powers of the loop around `(1, -1)` and `(1, 1)`.

## Main results

* `Canon.PlatModel.span_pow_sup_eq_top`
-/

noncomputable section

open Set Function MulOpposite
open scoped Manifold ContDiff

namespace Canon.Skein

open SlopeTriangle

variable {R : Type*} [CommRing R] {𝒜 : Type*} [Ring 𝒜] [Algebra R 𝒜] {q : Rˣ}
  {T₀ T : SlopeTriangle 𝒜}

/-- A triangle in the opposite algebra. -/
def SlopeTriangle.opposite (T : SlopeTriangle 𝒜) : SlopeTriangle 𝒜ᵐᵒᵖ :=
  T.map op id

lemma SlopeTriangle.IsTriangle.opposite (h : IsTriangle q T) : IsTriangle q⁻¹ T.opposite := by
  have key : ∀ u v w c : 𝒜, (q : R) • (u * v) - (↑q⁻¹ : R) • (v * u) =
      ((q : R) ^ 2 - (↑q⁻¹ : R) ^ 2) • w + ((q : R) - ↑q⁻¹) • c →
      (↑q⁻¹ : R) • (op u * op v) - (q : R) • (op v * op u) =
        ((↑q⁻¹ : R) ^ 2 - (q : R) ^ 2) • op w + ((↑q⁻¹ : R) - q) • op c := fun u v w c hU => by
    apply unop_injective
    simp only [unop_sub, unop_add, unop_smul, unop_mul, unop_op]
    rw [← neg_sub, hU]
    module
  have key' : ∀ {U : SlopeTriangle 𝒜}, SlopeTriangle.Rel q U → SlopeTriangle.Rel q⁻¹ U.opposite :=
    fun {U} hU => by
      unfold SlopeTriangle.Rel at *
      rw [inv_inv]
      exact key U.1.elem U.2.1.elem U.2.2.elem U.2.2.const hU
  exact ⟨key' h.rel, key' (U := SlopeTriangle.rotate T) h.rel₁,
    key' (U := SlopeTriangle.rotate (SlopeTriangle.rotate T)) h.rel₂, fun x => by
    obtain ⟨a, b, c⟩ := h.central x.unop
    exact ⟨unop_injective a.symm, unop_injective b.symm, unop_injective c.symm⟩⟩

lemma SlopeTriangle.IsTriangle.flip_opposite (h : IsTriangle q T) :
    (SlopeTriangle.flip q T).opposite = SlopeTriangle.flip q⁻¹ T.opposite := by
  refine Prod.ext rfl (Prod.ext rfl (SlopeVertex.ext ?_ rfl rfl))
  show op (SlopeTriangle.flip q T).2.2.elem = (SlopeTriangle.flip q⁻¹ T.opposite).2.2.elem
  rw [h.flip_elem]
  simp [SlopeTriangle.flip, SlopeTriangle.opposite, SlopeTriangle.map, SlopeVertex.map]

/-- A reached triangle is reached in the opposite algebra for the inverse parameter. -/
theorem Reaches.opposite (h₀ : IsTriangle q T₀) (h : Reaches q T₀ T) :
    Reaches q⁻¹ T₀.opposite T.opposite := by
  suffices key : IsTriangle q T ∧ Reaches q⁻¹ T₀.opposite T.opposite from key.2
  induction h with
  | refl => exact ⟨h₀, .refl⟩
  | rotate _ ih => exact ⟨ih.1.rotated, ih.2.rotate⟩
  | flip _ ih => exact ⟨ih.1.flipped, by rw [ih.1.flip_opposite]; exact ih.2.flip⟩

/-- The span of the iterates of a vector is stable. -/
lemma apply_mem_span_range_pow {K M : Type*} [Semiring K] [AddCommMonoid M] [Module K M]
    (f : Module.End K M) (v : M) {s : M}
    (hs : s ∈ Submodule.span K (Set.range fun n : ℕ => (f ^ n) v)) :
    f s ∈ Submodule.span K (Set.range fun n : ℕ => (f ^ n) v) := by
  refine (Submodule.span_le (p := (Submodule.span K _).comap f)).2 ?_ hs
  rintro _ ⟨n, rfl⟩
  exact Submodule.subset_span ⟨n + 1, LinearMap.congr_fun (pow_succ' f n) v⟩

/-- The opposite algebra reverses two products in a sum. -/
lemma apply_op_add_mul {B : Type*} [Semiring B] [Algebra R B] (φ : 𝒜ᵐᵒᵖ →ₐ[R] B) (u v u' v' : 𝒜) :
    φ (op (u * v + u' * v')) = φ (op v) * φ (op u) + φ (op v') * φ (op u') := by
  simp

variable {K S : Type*} [CommRing K] [Algebra R K] [AddCommGroup S] [Module R S] [Module K S]
  [IsScalarTower R K S]

/-- Reduction by a slope curve in a module over the opposite algebra. -/
theorem span_pow_apply_sup_eq_top_of_opposite (act : 𝒜ᵐᵒᵖ →ₐ[R] Module.End K S) (v₀ : S)
    (hT₀ : IsTriangle q T₀) (hform₀ : T₀.1.form = (1, 0, 0)) (hform₁ : T₀.2.1.form = (0, 0, 1))
    (hform₂ : T₀.2.2.form = (1, 1, 1)) {g a b : R} {c₀ c k : K}
    (hg : g = -((q : R) + ↑q⁻¹)) (ha : a = -(↑q⁻¹ : R) ^ 2)
    (hG : act (op T₀.1.elem) v₀ = g • v₀)
    (hZ : act (op T₀.2.2.elem) v₀ = a • act (op T₀.2.1.elem) v₀ + b • k • v₀)
    (hc₀ : ∀ s, act (op T₀.1.const) s = c₀ • s) (hc₁ : ∀ s, act (op T₀.2.1.const) s = c • s)
    (hc₂ : ∀ s, act (op T₀.2.2.const) s = c • s)
    (hgen : Submodule.span K (Set.range fun n : ℕ => (act (op T₀.2.1.elem) ^ n) v₀) = ⊤)
    (hT : Reaches q T₀ T) {n : ℕ} (hn : 0 < n) (hform : T.1.form.2.2 = (n : ℤ) ^ 2) (r : K)
    (N : Submodule K S) (hN : ∀ s, act (op T.1.elem) s - r • s ∈ N) :
    Submodule.span K ((fun j => (act (op T₀.2.1.elem) ^ j) v₀) '' Set.Iio n) ⊔ N = ⊤ := by
  refine span_pow_apply_sup_eq_top act v₀ hT₀.opposite hform₀ hform₁ hform₂
    (β := algebraMap R K b * k) ?_ ?_ hc₀ hc₁ hc₂ hgen (hT.opposite hT₀) hn hform r N hN
  · rw [algebraMap_smul, inv_inv, add_comm, ← hg]
    exact hG
  · rw [algebraMap_smul, mul_smul, algebraMap_smul, ← ha]
    exact hZ

end Canon.Skein

namespace Canon.PlatModel

open Canon.Skein (SlopeTriangle Reaches)
open Canon.Skein.SlopeTriangle (IsTriangle)
open Canon.Skein.FourPuncturedSphere (holeLoop outerLoop pairLoop commute_holeLoop
  commute_outerLoop)
open Canon.Skein.Closure (sn cn)
open Canon.Skein.TwicePuncturedDisc (standardLoop loopLeft loopRight loopOuter)

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The meridians of the two arcs: the algebra of the puncture loops about `(1, -1)` and
`(1, 1)`. -/
def meridianAlgebra : Subalgebra R (Module.End R (SkeinModule upperOrientation R A)) :=
  Algebra.adjoin R {markedAction R A (op ((holeLoop 1).skein _ R A)),
    markedAction R A (op ((holeLoop 2).skein _ R A))}

lemma meridianAlgebra_le_map : meridianAlgebra R A ≤ (Subalgebra.center R
    (SkeinAlgebra Skein.FourPuncturedSphere.orientation R A)ᵐᵒᵖ).map (markedAction R A) := by
  refine Algebra.adjoin_le ?_
  rintro _ (rfl | rfl) <;>
  · refine ⟨_, Subalgebra.mem_center_iff.2 fun x => ?_, rfl⟩
    exact unop_injective (commute_holeLoop R A _ x.unop).eq

instance meridianAlgebra.instCommRing : CommRing (meridianAlgebra R A) where
  __ := (inferInstance : Ring (meridianAlgebra R A))
  mul_comm f g := by
    obtain ⟨u, hu, e⟩ := meridianAlgebra_le_map R A f.2
    obtain ⟨v, -, e'⟩ := meridianAlgebra_le_map R A g.2
    refine Subtype.ext ?_
    show f.1 * g.1 = g.1 * f.1
    rw [← e, ← e']
    show markedAction R A u * markedAction R A v = markedAction R A v * markedAction R A u
    rw [← map_mul, ← map_mul, Subalgebra.mem_center_iff.1 hu v]

lemma commute_markedAction (k : meridianAlgebra R A)
    (u : (SkeinAlgebra Skein.FourPuncturedSphere.orientation R A)ᵐᵒᵖ)
    (x : SkeinModule upperOrientation R A) :
    markedAction R A u (k • x) = k • markedAction R A u x := by
  obtain ⟨v, hv, e⟩ := meridianAlgebra_le_map R A k.2
  show markedAction R A u (k.1 x) = k.1 (markedAction R A u x)
  rw [← e]
  show (markedAction R A u * markedAction R A v) x = (markedAction R A v * markedAction R A u) x
  rw [← map_mul, ← map_mul, Subalgebra.mem_center_iff.1 hv u]

/-- The action of the skeins of the marked half plane, linear over the meridians. -/
def meridianAction : (SkeinAlgebra Skein.FourPuncturedSphere.orientation R A)ᵐᵒᵖ →ₐ[R]
    Module.End (meridianAlgebra R A) (SkeinModule upperOrientation R A) where
  toFun u :=
    { toFun := markedAction R A u
      map_add' := map_add _
      map_smul' := fun k x => commute_markedAction R A k u x }
  map_one' := LinearMap.ext fun x => by simp
  map_mul' u v := LinearMap.ext fun x => by simp
  map_zero' := LinearMap.ext fun x => by simp
  map_add' u v := LinearMap.ext fun x => by simp
  commutes' r := LinearMap.ext fun x =>
    (DFunLike.congr_fun ((markedAction R A).commutes r) x).trans rfl

lemma meridianAction_apply (u : (SkeinAlgebra Skein.FourPuncturedSphere.orientation R A)ᵐᵒᵖ)
    (x : SkeinModule upperOrientation R A) :
    meridianAction R A u x = markedAction R A u x := rfl

/-- The meridian of the arc in `y = -1`. -/
def meridianOne : meridianAlgebra R A :=
  ⟨markedAction R A (op ((holeLoop 1).skein _ R A)), Algebra.subset_adjoin (by simp)⟩

/-- The meridian of the arc in `y = 1`. -/
def meridianTwo : meridianAlgebra R A :=
  ⟨markedAction R A (op ((holeLoop 2).skein _ R A)), Algebra.subset_adjoin (by simp)⟩

/-- A submodule over the meridians that contains the empty skein and is stable under the loop
around `(1, -1)` and `(1, 1)` is everything. -/
lemma mem_of_stable (M : Submodule (meridianAlgebra R A) (SkeinModule upperOrientation R A))
    (h0 : handlebodyVacuum R A ∈ M)
    (hY : ∀ s ∈ M, markedAction R A (op ((pairLoop 1).skein _ R A)) s ∈ M)
    (x : SkeinModule upperOrientation R A) : x ∈ M := by
  obtain ⟨w, hw, rfl⟩ := exists_markedAction_eq R A x
  suffices h : ∀ s ∈ M, markedAction R A (op w) s ∈ M from h _ h0
  induction hw using Algebra.adjoin_induction with
  | mem y hy =>
    intro s hs
    rcases hy with rfl | rfl | rfl
    · exact M.smul_mem (meridianOne R A) hs
    · exact M.smul_mem (meridianTwo R A) hs
    · exact hY s hs
  | algebraMap r =>
    intro s hs
    rw [show op (algebraMap R (SkeinAlgebra Skein.FourPuncturedSphere.orientation R A) r) =
      algebraMap R _ r from rfl, AlgHom.commutes]
    exact M.smul_of_tower_mem r hs
  | add a b _ _ ha hb =>
    intro s hs
    rw [op_add, map_add]
    exact add_mem (ha s hs) (hb s hs)
  | mul a b _ _ ha hb =>
    intro s hs
    rw [op_mul, map_mul]
    exact hb _ (ha s hs)

/-- The powers of the loop around `(1, -1)` and `(1, 1)` on the empty skein generate over the
meridians. -/
theorem span_pow_vacuum : Submodule.span (meridianAlgebra R A) (Set.range fun n : ℕ =>
    (meridianAction R A (op ((pairLoop 1).skein _ R A)) ^ n) (handlebodyVacuum R A)) = ⊤ := by
  refine eq_top_iff.2 fun x _ => mem_of_stable R A _ ?_ (fun s hs => ?_) x
  · exact Submodule.subset_span ⟨0, LinearMap.congr_fun (pow_zero _) _⟩
  exact Skein.apply_mem_span_range_pow (meridianAction R A _) (handlebodyVacuum R A) hs

/-- The loop around both ends of both arcs acts as the meridian loop about `(1, 1)`. -/
lemma markedAction_outerLoop :
    markedAction R A (op (outerLoop.skein _ R A)) =
      markedAction R A (op ((holeLoop 2).skein _ R A)) :=
  markedAction_eq_of_empty R A (commute_outerLoop R A) (commute_holeLoop R A 2)
    (markedAction_outerLoop_empty R A)

variable {R A}

/-- The diagonal loop acts on the empty skein as in the model. -/
lemma markedAction_diagonal_vacuum
    {Z : SkeinAlgebra Skein.FourPuncturedSphere.orientation R A}
    {g : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) fourPuncturedPlane}
    (hg : ∀ t, (g t : ℝ × ℝ) = (5 / 4 * cn t, 5 / 4 * cn t + 1 / 2 * sn t))
    (hZ : inclusionHom R A Z = g.skein planarOrientation R A) :
    markedAction R A (op Z) (handlebodyVacuum R A) =
      (-(↑A⁻¹ : R) ^ 4) • markedAction R A (op ((pairLoop 1).skein _ R A)) (handlebodyVacuum R A) +
        (-(↑A⁻¹ : R) ^ 2) • (meridianOne R A * meridianTwo R A) • handlebodyVacuum R A := by
  have e0 : collarUnion R A ((leftOval 0).skein planarOrientation R A) (handlebodyVacuum R A) =
      collarUnion R A ((rightOval 1).skein planarOrientation R A) (handlebodyVacuum R A) :=
    (collarUnion_rightOval 1).symm
  have e1 : collarUnion R A ((leftOval 1).skein planarOrientation R A) (handlebodyVacuum R A) =
      collarUnion R A ((rightOval 0).skein planarOrientation R A) (handlebodyVacuum R A) :=
    (collarUnion_rightOval 0).symm
  have e2 : collarUnion R A ((leftOval 2).skein planarOrientation R A) (handlebodyVacuum R A) =
      markedAction R A (op ((pairLoop 1).skein _ R A)) (handlebodyVacuum R A) := by
    rw [markedAction_apply, inclusionHom_pairLoop]
    exact (collarUnion_rightOval 2).symm
  have hc : Commute ((leftOval 1).skein planarOrientation R A)
      ((rightOval 1).skein planarOrientation R A) := by
    rw [← halfPlaneHom_standardLoop]
    exact commute_halfPlaneHom_rightOval _ 1
  have e01 : collarUnion R A ((leftOval 0).skein planarOrientation R A *
      (leftOval 1).skein planarOrientation R A) (handlebodyVacuum R A) = markedAction R A
          (op ((holeLoop 1).skein _ R A))
        (markedAction R A (op ((holeLoop 2).skein _ R A)) (handlebodyVacuum R A)) := by
    refine ((collarUnion_mul R A _ _ _).trans
      (congrArg (collarUnion R A ((leftOval 1).skein planarOrientation R A)) e0)).trans ?_
    refine ((collarUnion_mul R A _ _ _).symm.trans
      (congrArg (fun y => collarUnion R A y (handlebodyVacuum R A)) hc.eq.symm)).trans ?_
    refine ((collarUnion_mul R A _ _ _).trans
      (congrArg (collarUnion R A ((rightOval 1).skein planarOrientation R A)) e1)).trans ?_
    rw [← inclusionHom_holeLoop.2.1, ← inclusionHom_holeLoop.2.2]
    rfl
  have himage : halfPlaneHom R A ((-(↑A⁻¹ : R) ^ 4) •
        loopOuter.skein Skein.TwicePuncturedDisc.orientation R A +
      (-(↑A⁻¹ : R) ^ 2) • (loopLeft.skein Skein.TwicePuncturedDisc.orientation R A *
        loopRight.skein Skein.TwicePuncturedDisc.orientation R A)) =
      (-(↑A⁻¹ : R) ^ 4) • (leftOval 2).skein planarOrientation R A + (-(↑A⁻¹ : R) ^ 2) •
        ((leftOval 0).skein planarOrientation R A * (leftOval 1).skein planarOrientation R A) := by
    rw [← halfPlaneHom_standardLoop 0, ← halfPlaneHom_standardLoop 1,
      ← halfPlaneHom_standardLoop 2, map_add, map_smul, map_smul, map_mul]
    rfl
  refine ((markedAction_apply R A Z _).trans
    ((congrArg (fun y => collarUnion R A y (handlebodyVacuum R A)) hZ).trans
      ((collarUnion_diagonal_vacuum R A g hg).trans ((map_handlebodyEmbedding_eq R A _).trans
        (congrArg (fun y => collarUnion R A y (handlebodyVacuum R A)) himage))))).trans ?_
  have hlin : ∀ (a b : R) (u v : SkeinAlgebra planarOrientation R A)
      (y : SkeinModule upperOrientation R A),
      collarUnion R A (a • u + b • v) y = a • collarUnion R A u y + b • collarUnion R A v y :=
    fun a b u v y => by simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  refine (hlin _ _ _ _ _).trans ?_
  rw [e2, e01]
  rfl

/-- A sum of two products of loops that act as meridians acts as a meridian scalar. -/
lemma meridianAction_op_add_mul {u v u' v' : SkeinAlgebra Skein.FourPuncturedSphere.orientation R A}
    {k l k' l' : meridianAlgebra R A} (e : markedAction R A (op u) = k.1)
    (f : markedAction R A (op v) = l.1) (e' : markedAction R A (op u') = k'.1)
    (f' : markedAction R A (op v') = l'.1) (s : SkeinModule upperOrientation R A) :
    meridianAction R A (op (u * v + u' * v')) s = (l * k + l' * k') • s := by
  have key : markedAction R A (op (u * v + u' * v')) = l.1 * k.1 + l'.1 * k'.1 :=
    (Skein.apply_op_add_mul (markedAction R A) u v u' v').trans
      (congrArg₂ (· + ·) (congrArg₂ (· * ·) f e) (congrArg₂ (· * ·) f' e'))
  exact (LinearMap.congr_fun key s).trans rfl

/-- **Reduction by a slope curve.** A curve of height `b` reached from the base triangle that acts
as the scalar `r` modulo `N` leaves the powers below `b` of the loop around `(1, -1)` and
`(1, 1)` on the empty skein to span modulo `N`. -/
theorem span_pow_sup_eq_top
    {T₀ T : SlopeTriangle (SkeinAlgebra Skein.FourPuncturedSphere.orientation R A)}
    (hT₀ : IsTriangle (A ^ 2) T₀) (hG : T₀.1.elem = (pairLoop 0).skein _ R A)
    (hY : T₀.2.1.elem = (pairLoop 1).skein _ R A)
    {g : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) fourPuncturedPlane}
    (hg : ∀ t, (g t : ℝ × ℝ) = (5 / 4 * cn t, 5 / 4 * cn t + 1 / 2 * sn t))
    (hZ : inclusionHom R A T₀.2.2.elem = g.skein planarOrientation R A)
    (hc₀ : T₀.1.const = outerLoop.skein _ R A * (holeLoop 2).skein _ R A +
      (holeLoop 0).skein _ R A * (holeLoop 1).skein _ R A)
    (hc₁ : T₀.2.1.const = outerLoop.skein _ R A * (holeLoop 0).skein _ R A +
      (holeLoop 1).skein _ R A * (holeLoop 2).skein _ R A)
    (hc₂ : T₀.2.2.const = outerLoop.skein _ R A * (holeLoop 1).skein _ R A +
      (holeLoop 0).skein _ R A * (holeLoop 2).skein _ R A)
    (hform₀ : T₀.1.form = (1, 0, 0)) (hform₁ : T₀.2.1.form = (0, 0, 1))
    (hform₂ : T₀.2.2.form = (1, 1, 1))
    (hT : Reaches (A ^ 2) T₀ T) {b : ℕ} (hb : 0 < b) (hform : T.1.form.2.2 = (b : ℤ) ^ 2)
    (r : meridianAlgebra R A)
    (N : Submodule (meridianAlgebra R A) (SkeinModule upperOrientation R A))
    (hN : ∀ s, markedAction R A (op T.1.elem) s - r • s ∈ N) :
    Submodule.span (meridianAlgebra R A) ((fun j =>
      (meridianAction R A (op ((pairLoop 1).skein _ R A)) ^ j) (handlebodyVacuum R A)) ''
        Set.Iio b) ⊔ N = ⊤ := by
  have hh : markedAction R A (op ((holeLoop 0).skein _ R A)) = (meridianOne R A).1 :=
    markedAction_holeLoop R A
  have ho : markedAction R A (op (outerLoop.skein _ R A)) = (meridianTwo R A).1 :=
    markedAction_outerLoop R A
  have h₁ : markedAction R A (op ((holeLoop 1).skein _ R A)) = (meridianOne R A).1 := rfl
  have h₂ : markedAction R A (op ((holeLoop 2).skein _ R A)) = (meridianTwo R A).1 := rfl
  have hq : ((((A ^ 2)⁻¹ : Rˣ) : R)) = (↑A⁻¹ : R) ^ 2 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
  have eY : meridianAction R A (op T₀.2.1.elem) = meridianAction R A
      (op ((pairLoop 1).skein _ R A)) := congrArg (fun y => meridianAction R A (op y)) hY
  rw [← eY]
  refine Skein.span_pow_apply_sup_eq_top_of_opposite (meridianAction R A) (handlebodyVacuum R A)
    hT₀ hform₀ hform₁ hform₂ (k := meridianOne R A * meridianTwo R A)
    (g := -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) (a := -(↑A⁻¹ : R) ^ 4) (b := -(↑A⁻¹ : R) ^ 2) ?_ ?_ ?_ ?_
    (fun s => (congrArg (fun y => meridianAction R A (op y) s) hc₀).trans
      (meridianAction_op_add_mul ho h₂ hh h₁ s))
    (fun s => (congrArg (fun y => meridianAction R A (op y) s) hc₁).trans
      (meridianAction_op_add_mul ho hh h₁ h₂ s))
    (fun s => (congrArg (fun y => meridianAction R A (op y) s) hc₂).trans
      (meridianAction_op_add_mul ho h₁ hh h₂ s))
    ?_ hT hb hform r N hN
  · rw [hq, Units.val_pow_eq_pow_val]
  · rw [hq, ← pow_mul]
  · exact (congrArg (fun y => markedAction R A (op y) (handlebodyVacuum R A)) hG).trans
      (markedAction_pairLoop_empty R A)
  · refine (meridianAction_apply R A _ _).trans ((markedAction_diagonal_vacuum hg hZ).trans ?_)
    refine congrArg₂ (· + ·) (congrArg (fun y => (-(↑A⁻¹ : R) ^ 4) • y) ?_) ?_
    · exact (congrArg (fun y => markedAction R A (op y) (handlebodyVacuum R A)) hY).symm
    · rfl
  · exact (congrArg (fun f : Module.End (meridianAlgebra R A) (SkeinModule upperOrientation R A) =>
      Submodule.span (meridianAlgebra R A) (Set.range fun n : ℕ => (f ^ n) (handlebodyVacuum R A)))
      eY).trans (span_pow_vacuum R A)

end Canon.PlatModel

end
