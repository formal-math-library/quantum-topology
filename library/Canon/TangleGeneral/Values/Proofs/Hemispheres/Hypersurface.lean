import Canon.Lemmas.Tangle.Higher.Point
import Canon.Lemmas.TangleGeneral.AddLinePlane
import Canon.Tangle.Higher.Tang

/-!
# Tangles cut out by one equation

In a coordinate plane of one dimension more than the tangle, spanned by the last direction of
space and the times, a smooth function cuts out a family of tangles as soon as its gradient along
the plane does not vanish on it and has, over the interval of a direction, a component before that
direction.  Turning the gradient through nonzero vectors to the unit vector of the direction of
space frames it.  Caps of every dimension and the spheres bounding them have this form.

## Main definitions

* `TangleGeneral.Values.Equation j n l K`, `Hypersurface j n l K`: the data.
* `TangleGeneral.Values.Equation.toBord`: the family of bordisms.
* `TangleGeneral.Values.Hypersurface.toTang`: the framed tangle.
* `TangleGeneral.Values.Hypersurface.reindex`: selected intervals.

## Main results

* `TangleGeneral.Values.Hypersurface.reindex_toTang`: the reindexing of the tangle.
-/

open Set Function Module HigherBord HigherTangle
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace TangleGeneral.Values

variable {j n l : ℕ}

/-- The directions of space before the last one. -/
abbrev fixedAxis (a : Fin j) : Fin (j + 1 + n) :=
  Fin.castAdd n a.castSucc

/-- A point with its parameter lies on the zero set of an equation in the coordinate plane, inside
the boxes. -/
def IsZero {K : Fin (j + 1 + n) → ℕ} (I : ∀ i, IntSimplex (K i) l)
    (f : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ)
    (q : (Fin (j + 1 + n) → ℝ) × ExtSimplex l) : Prop :=
  (∀ a : Fin j, q.1 (fixedAxis a) = 0) ∧ f (q.1, q.2.1) = 0 ∧ q ∈ boxFamily I

/-- The component of the gradient of an equation along a coordinate. -/
def gradient (f : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ)
    (q : (Fin (j + 1 + n) → ℝ) × ExtSimplex l) (i : Fin (j + 1 + n)) : ℝ :=
  fderiv ℝ f (q.1, q.2.1) (Pi.single i 1, 0)

/-- An equation in the plane of the last direction of space and the times, whose gradient along
the plane vanishes nowhere on the zeros and has a component before each interval met by them. -/
structure Equation (j n l : ℕ) (K : Fin (j + 1 + n) → ℕ) where
  /-- The intervals. -/
  I : ∀ i, IntSimplex (K i) l
  /-- The equation. -/
  eqn : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ
  /-- It is smooth. -/
  contDiff_eqn : ContDiff ℝ ∞ eqn
  /-- The gradient has a component along the plane. -/
  exists_gradient_ne_zero : ∀ q, IsZero I eqn q →
    ∃ a : Fin (j + 1 + n), j ≤ (a : ℕ) ∧ gradient eqn q a ≠ 0
  /-- Over the interval of a direction the gradient has a component before it. -/
  cut : ∀ q, IsZero I eqn q → ∀ i t, (I i).a t q.2 ≤ q.1 i → q.1 i ≤ (I i).b t q.2 →
    ∃ a : Fin (j + 1 + n), j ≤ (a : ℕ) ∧ a < i ∧ gradient eqn q a ≠ 0

/-- An equation with vectors which turn its gradient to the unit vector of the last direction of
space. -/
structure Hypersurface (j n l : ℕ) (K : Fin (j + 1 + n) → ℕ) extends Equation j n l K where
  /-- The turning vectors. -/
  line : ((Fin (j + 1 + n) → ℝ) × ExtSimplex l) × unitInterval → Fin (j + 1 + n) → ℝ
  /-- They are continuous. -/
  continuous_line : Continuous line
  /-- They lie in the plane. -/
  line_fixed : ∀ p (a : Fin j), line p (fixedAxis a) = 0
  /-- They vanish nowhere on the zero set. -/
  line_ne_zero : ∀ q, IsZero I eqn q → ∀ t, line (q, t) ≠ 0
  /-- They start at the gradient along the plane. -/
  line_zero : ∀ q, IsZero I eqn q → ∀ i : Fin (j + 1 + n), j ≤ (i : ℕ) →
    line (q, 0) i = gradient eqn q i
  /-- They end at the unit vector of the last direction of space. -/
  line_one : ∀ q, IsZero I eqn q → line (q, 1) = Pi.single (Fin.castAdd n (Fin.last j)) 1

/-- The gradient along the plane. -/
def planeGradient (f : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ)
    (q : (Fin (j + 1 + n) → ℝ) × ExtSimplex l) : Fin (j + 1 + n) → ℝ :=
  fun i => if j ≤ (i : ℕ) then gradient f q i else 0

/-- A zero set of a smooth map with surjective derivative projects submersively as the kernel of
the derivative does. -/
theorem isSubmersiveOnAt_of_zeroSet {E W G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [AddCommGroup G]
    [Module ℝ G] {f : E → W} (hf : ContDiff ℝ ∞ f) {M U : Set E} {x : E} {d : ℕ}
    (hd : finrank ℝ W + d = finrank ℝ E) (hU : IsOpen U) (hxU : x ∈ U) (hxM : x ∈ M)
    (hM : M ∩ U = f ⁻¹' {0} ∩ U) {f' : E →L[ℝ] W} (hf' : HasFDerivAt f f' x)
    (hs : Surjective f') (p : E →ₗ[ℝ] G) (T : Submodule ℝ G) (hmaps : ∀ e, f' e = 0 → p e ∈ T)
    (honto : ∀ w ∈ T, ∃ e, f' e = 0 ∧ p e = w) : IsSubmersiveOnAt d M p T x := by
  obtain ⟨φ⟩ : Nonempty (W ≃L[ℝ] (Fin (finrank ℝ W) → ℝ)) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by simp)⟩
  have hd' : fderiv ℝ (φ ∘ f) x = (φ : W →L[ℝ] Fin (finrank ℝ W) → ℝ).comp f' :=
    (φ.hasFDerivAt.comp x hf').fderiv
  refine ⟨hxM, _, φ ∘ f, hd, ⟨φ.contDiff.comp hf, ?_, U, hU, hxU, ?_⟩, fun e he => ?_,
    fun w hw => ?_⟩
  · rw [hd']
    exact φ.surjective.comp hs
  · rw [hM]
    ext z
    simp
  · rw [hd'] at he
    exact hmaps e (φ.injective (he.trans (map_zero φ).symm))
  · obtain ⟨e, he, hpe⟩ := honto w hw
    exact ⟨e, by rw [hd', ContinuousLinearMap.comp_apply, he, map_zero], hpe⟩

/-- The Euclidean vector with given coordinates. -/
def planeVector (w : Fin (j + 1 + n) → ℝ) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (j + 1 + n)) :=
  WithLp.toLp 2 (Sum.elim Fin.elim0 w)

/-- The coordinates in the directions of space before the last. -/
def fixedMap (j n : ℕ) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (j + 1 + n)) →L[ℝ] (Fin j → ℝ) :=
  ContinuousLinearMap.pi fun a => EuclideanSpace.proj (Sum.inr (fixedAxis a))

/-- The coordinates in the directions of space before the last can be prescribed. -/
theorem surjective_fixedMap : Surjective (fixedMap j n) := fun w =>
  ⟨planeVector fun i => if h : (i : ℕ) < j then w ⟨i, h⟩ else 0, funext fun a => by
    simp [fixedMap, planeVector]⟩

/-- The span of the axes of space before the last. -/
def fixedPlane (j n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin 0 ⊕ Fin (j + 1 + n))) :=
  (fixedMap j n).kerᗮ

/-- It has one dimension for each of these axes. -/
theorem finrank_fixedPlane : finrank ℝ (fixedPlane j n) = j := by
  have h₁ := (fixedMap j n).ker.finrank_add_finrank_orthogonal
  have h₂ := LinearMap.finrank_range_add_finrank_ker (fixedMap j n).toLinearMap
  rw [LinearMap.range_eq_top.2 surjective_fixedMap, finrank_top, finrank_fin_fun] at h₂
  change _ + finrank ℝ (fixedMap j n).ker = _ at h₂
  simp only [fixedPlane, finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin] at h₁ h₂ ⊢
  exact Nat.add_left_cancel (h₁.trans (h₂.symm.trans (Nat.add_comm _ _)))

/-- The vectors orthogonal to it are those of the coordinate plane. -/
theorem mem_orthogonal_fixedPlane {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (j + 1 + n))} :
    v ∈ (fixedPlane j n)ᗮ ↔ ∀ a : Fin j, v (Sum.inr (fixedAxis a)) = 0 := by
  simp [fixedPlane, fixedMap, funext_iff]

/-- With the last axis of space it is the base plane. -/
theorem fixedPlane_sup_axis :
    fixedPlane j n ⊔ ℝ ∙ planeVector (Pi.single (Fin.castAdd n (Fin.last j)) 1) =
      basePlane 0 (j + 1) n := by
  have hv : planeVector (Pi.single (Fin.castAdd n (Fin.last j)) 1) ∈ (fixedPlane j n)ᗮ :=
    mem_orthogonal_fixedPlane.2 fun a => by
      have : Fin.castAdd n (Fin.last j) ≠ fixedAxis a := fun h =>
        (Fin.castSucc_lt_last a).ne ((Fin.castAdd_injective _ _ h).symm)
      simp [planeVector, this.symm]
  refine Submodule.eq_of_le_of_finrank_eq (sup_le ?_ ?_) ?_
  · rw [← orthogonal_ker_fibrePointMap]
    refine Submodule.orthogonal_le fun v hv => ?_
    rw [mem_fibrePointKer, fibrePointMap_apply] at hv
    exact funext fun a => congrFun (congrArg Prod.snd hv) a.castSucc
  · rw [Submodule.span_singleton_le_iff_mem]
    intro i
    have : Fin.castAdd n (Fin.last j) ≠ Fin.natAdd (j + 1) i :=
      Fin.ne_of_val_ne (by simp; omega)
    simp [planeVector, this.symm]
  · rw [Submodule.finrank_sup_span_singleton fun h => ?_, finrank_fixedPlane, finrank_basePlane,
      zero_add]
    have := congrArg (fun v => v (Sum.inr (Fin.castAdd n (Fin.last j))))
      (inner_self_eq_zero (𝕜 := ℝ).1 (hv _ h))
    simp [planeVector] at this

namespace Equation

variable {K K' : Fin (j + 1 + n) → ℕ} (H : Equation j n l K)

/-- The points of the tangle. -/
def carrier : Set (Total 0 (j + 1 + n) l) :=
  {x | IsZero H.I H.eqn x.2}

/-- The derivative of the equation along the coordinates is the pairing with the gradient. -/
theorem fderiv_apply (q : (Fin (j + 1 + n) → ℝ) × ExtSimplex l) (w : Fin (j + 1 + n) → ℝ) :
    fderiv ℝ H.eqn (q.1, q.2.1) (w, 0) = ∑ i, w i * gradient H.eqn q i := by
  rw [show ((w, 0) : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ)) =
      ∑ i, w i • ((Pi.single i 1, 0) : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ)) from
    Prod.ext (funext fun i => by simp [Prod.fst_sum, Pi.single_apply]) (by simp [Prod.snd_sum])]
  simp only [map_sum, map_smul, gradient, smul_eq_mul]

/-- A projection of the points is submersive when vectors killed by the derivatives cover its
target. -/
theorem isSubmersiveOnAt_carrier {G : Type*} [AddCommGroup G] [Module ℝ G]
    (p : Ambient 0 (j + 1 + n) l →ₗ[ℝ] G) (T : Submodule ℝ G) {x : Total 0 (j + 1 + n) l}
    (hx : x ∈ H.carrier) (hmaps : ∀ e, e.2.2 ∈ simplexDirection l → p e ∈ T)
    (honto : ∀ w ∈ T, ∃ e : Ambient 0 (j + 1 + n) l, (∀ a : Fin j, e.2.1 (fixedAxis a) = 0) ∧
      e.2.2 ∈ simplexDirection l ∧ fderiv ℝ H.eqn (x.2.1, x.2.2.1) (e.2.1, e.2.2) = 0 ∧ p e = w) :
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' H.carrier) p T x.toAmbient := by
  obtain ⟨U, hU, hUI⟩ := exists_isOpen_ambient_box 0 H.I
  have hbox : ∀ y ∈ H.carrier, y.2 ∈ boxFamily H.I := fun y hy => hy.2.2
  let π : Ambient 0 (j + 1 + n) l →L[ℝ] (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ) :=
    ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) _
  let L : Ambient 0 (j + 1 + n) l →L[ℝ] (Fin j → ℝ) :=
    ContinuousLinearMap.pi fun a => (ContinuousLinearMap.proj (fixedAxis a)).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp π)
  let S : Ambient 0 (j + 1 + n) l →L[ℝ] ℝ :=
    (∑ i, ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℝ _ _).comp π)
  let f : Ambient 0 (j + 1 + n) l → (Fin j → ℝ) × ℝ × ℝ :=
    fun z => (L z, H.eqn (π z), S z - 1)
  have hS : ∀ z, S z = ∑ i, z.2.2 i := fun z => by simp [S, π]
  have hf' : HasFDerivAt f (L.prod (((fderiv ℝ H.eqn (x.2.1, x.2.2.1)).comp π).prod S))
      x.toAmbient :=
    L.hasFDerivAt.prodMk (((H.contDiff_eqn.differentiable (by simp)
      (x.2.1, x.2.2.1)).hasFDerivAt.comp x.toAmbient π.hasFDerivAt).prodMk
        (S.hasFDerivAt.sub_const 1))
  obtain ⟨a, hja, hga⟩ := H.exists_gradient_ne_zero x.2 hx
  refine isSubmersiveOnAt_of_zeroSet (f := f) (M := Total.toAmbient '' H.carrier) (L.contDiff.prodMk
      ((H.contDiff_eqn.comp π.contDiff).prodMk (S.contDiff.sub contDiff_const)))
    (by simp [finrank_prod]; omega) hU ((hUI x).2 (hbox x hx)) ⟨x, hx, rfl⟩ ?_ hf'
    ?_ p T (fun e he => hmaps e ((mem_simplexDirection _).2 ?_)) fun w hw => ?_
  · ext z
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hzU⟩
      refine ⟨Prod.ext (funext fun b => hy.1 b) (Prod.ext hy.2.1 ?_), hzU⟩
      rw [show (f y.toAmbient).2.2 = S y.toAmbient - 1 from rfl, hS]
      exact sub_eq_zero.2 y.2.2.2
    · rintro ⟨hz, hzU⟩
      have h₃ : ∑ i, z.2.2 i = 1 := by
        rw [← hS]
        exact sub_eq_zero.1 (congrArg (fun w => w.2.2) hz)
      let y : Total 0 (j + 1 + n) l := (z.1, z.2.1, ⟨z.2.2, h₃⟩)
      have hy : IsZero H.I H.eqn y.2 := ⟨fun b => congrFun (congrArg Prod.fst hz) b,
        congrArg (fun w => w.2.1) hz, (hUI y).1 hzU⟩
      exact ⟨⟨y, hy, rfl⟩, hzU⟩
  · rintro ⟨v, c, c'⟩
    let u : Fin (j + 1 + n) → ℝ := fun i => if h : (i : ℕ) < j then v ⟨i, h⟩ else 0
    let h : Fin (l + 1) → ℝ := Pi.single 0 c'
    let r := (c - fderiv ℝ H.eqn (x.2.1, x.2.2.1) (u, h)) / gradient H.eqn x.2 a
    refine ⟨(0, u + r • Pi.single a 1, h), Prod.ext (funext fun b => ?_) (Prod.ext ?_ ?_)⟩
    · have hb : fixedAxis b ≠ a := Fin.ne_of_val_ne (by simp; omega)
      simp [L, π, u, hb]
    · show fderiv ℝ H.eqn (x.2.1, x.2.2.1) (u + r • Pi.single a 1, h) = c
      rw [show ((u + r • Pi.single a 1, h) : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ)) =
        (u, h) + r • ((Pi.single a 1, 0) : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ)) by simp,
        map_add, map_smul]
      change _ + r * gradient H.eqn x.2 a = c
      simp [r, div_mul_cancel₀ _ hga]
    · show S _ = c'
      rw [hS]
      simp [h]
  · rw [← hS]
    exact congrArg (fun w => w.2.2) he
  · obtain ⟨e, h₁, h₂, h₃, h₄⟩ := honto w hw
    refine ⟨e, Prod.ext (funext h₁) (Prod.ext h₃ ?_), h₄⟩
    exact (hS e).trans ((mem_simplexDirection _).1 h₂)

/-- The points are submersive onto the parameters. -/
theorem submersion {x : Total 0 (j + 1 + n) l} (hx : x ∈ H.carrier) :
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' H.carrier) (simplexProj 0 (j + 1 + n) l)
      (simplexDirection l) x.toAmbient := by
  obtain ⟨a, hja, hga⟩ := H.exists_gradient_ne_zero x.2 hx
  refine H.isSubmersiveOnAt_carrier _ _ hx (fun e he => he) fun w hw => ?_
  let r := -fderiv ℝ H.eqn (x.2.1, x.2.2.1) (0, w) / gradient H.eqn x.2 a
  refine ⟨(0, r • Pi.single a 1, w), fun b => ?_, hw, ?_, rfl⟩
  · have hb : fixedAxis b ≠ a := Fin.ne_of_val_ne (by simp; omega)
    simp [hb]
  · show fderiv ℝ H.eqn (x.2.1, x.2.2.1) (r • Pi.single a 1, w) = 0
    rw [show ((r • Pi.single a 1, w) : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ)) =
      (0, w) + r • ((Pi.single a 1, 0) : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ)) by simp,
      map_add, map_smul]
    change _ + r * gradient H.eqn x.2 a = 0
    simp [r, div_mul_cancel₀ _ hga]

/-- Over an interval the points are submersive onto the later coordinates. -/
theorem cut_submersive (i : Fin (j + 1 + n)) (t : Fin (K i + 1)) {x : Total 0 (j + 1 + n) l}
    (hx : x ∈ H.carrier) (h₁ : (H.I i).a t x.2.2 ≤ x.2.1 i) (h₂ : x.2.1 i ≤ (H.I i).b t x.2.2) :
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' H.carrier) (cutProj 0 (j + 1 + n) l i)
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
  obtain ⟨a, hja, hai, hga⟩ := H.cut x.2 hx i t h₁ h₂
  refine H.isSubmersiveOnAt_carrier _ _ hx (fun e he => ⟨trivial, he⟩) ?_
  rintro ⟨u, w⟩ huw
  let v : Fin (j + 1 + n) → ℝ := fun b => if h : i ≤ b then u ⟨b, h⟩ else 0
  let r := -fderiv ℝ H.eqn (x.2.1, x.2.2.1) (v, w) / gradient H.eqn x.2 a
  have hlt : (a : ℕ) < i := hai
  refine ⟨(0, v + r • Pi.single a 1, w), fun b => ?_, (Submodule.mem_prod.1 huw).2, ?_,
    Prod.ext (funext fun b => ?_) rfl⟩
  · have hb : fixedAxis b ≠ a := Fin.ne_of_val_ne (by simp; omega)
    have hb' : ¬ i ≤ fixedAxis b := by
      rw [Fin.le_def]
      simp
      omega
    simp [v, hb, hb']
  · show fderiv ℝ H.eqn (x.2.1, x.2.2.1) (v + r • Pi.single a 1, w) = 0
    rw [show ((v + r • Pi.single a 1, w) : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ)) =
      (v, w) + r • ((Pi.single a 1, 0) : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ)) by simp,
      map_add, map_smul]
    change _ + r * gradient H.eqn x.2 a = 0
    simp [r, div_mul_cancel₀ _ hga]
  · have hb : (b : Fin (j + 1 + n)) ≠ a := fun h => absurd (h ▸ b.2) (not_le.2 hai)
    simp [cutProj, v, hb, b.2]

/-- The family of bordisms. -/
def toBord : PBordSimplex 0 n (j + 1 + n) K l where
  I := H.I
  M := H.carrier
  subset_box _ hx := (show IsZero H.I H.eqn _ from hx).2.2
  isBounded := (Set.subsingleton_of_subsingleton :
    (Prod.fst '' H.carrier).Subsingleton).finite.isBounded
  isClosed x hx hbox := by
    have hC : IsClosed {y : Total 0 (j + 1 + n) l |
        (∀ a : Fin j, y.2.1 (fixedAxis a) = 0) ∧ H.eqn (y.2.1, y.2.2.1) = 0} := by
      rw [show {y : Total 0 (j + 1 + n) l | (∀ a : Fin j, y.2.1 (fixedAxis a) = 0) ∧
          H.eqn (y.2.1, y.2.2.1) = 0} = (⋂ a : Fin j, {y | y.2.1 (fixedAxis a) = 0}) ∩
            {y | H.eqn (y.2.1, y.2.2.1) = 0} by ext; simp]
      exact (isClosed_iInter fun a => isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (H.contDiff_eqn.continuous.comp (by fun_prop)) continuous_const)
    have hsub : H.carrier ⊆ {y : Total 0 (j + 1 + n) l |
        (∀ a : Fin j, y.2.1 (fixedAxis a) = 0) ∧ H.eqn (y.2.1, y.2.2.1) = 0} :=
      fun y (hy : IsZero H.I H.eqn y.2) => ⟨hy.1, hy.2.1⟩
    have h := closure_minimal hsub hC hx
    have hz : IsZero H.I H.eqn x.2 := ⟨h.1, h.2, hbox⟩
    exact hz
  proper Q hQ hQc := by
    rw [show H.carrier ∩ Prod.snd ⁻¹' Q = ((univ : Set (Fin 0 → ℝ)) ×ˢ Q) ∩
        {y : Total 0 (j + 1 + n) l | (∀ a : Fin j, y.2.1 (fixedAxis a) = 0) ∧
          H.eqn (y.2.1, y.2.2.1) = 0} from Set.ext fun y =>
      ⟨fun h => ⟨⟨trivial, h.2⟩, (show IsZero H.I H.eqn y.2 from h.1).1,
        (show IsZero H.I H.eqn y.2 from h.1).2.1⟩, fun h =>
          ⟨(show IsZero H.I H.eqn y.2 from ⟨h.2.1, h.2.2, hQ h.1.2⟩), h.1.2⟩⟩,
      show {y : Total 0 (j + 1 + n) l | (∀ a : Fin j, y.2.1 (fixedAxis a) = 0) ∧
          H.eqn (y.2.1, y.2.2.1) = 0} = (⋂ a : Fin j, {y | y.2.1 (fixedAxis a) = 0}) ∩
            {y | H.eqn (y.2.1, y.2.2.1) = 0} by ext; simp]
    exact (isCompact_univ.prod hQc).inter_right ((isClosed_iInter fun a =>
      isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (H.contDiff_eqn.continuous.comp (by fun_prop)) continuous_const))
  submersion _ hx := H.submersion hx
  cut_submersive i t _ hx h₁ h₂ := H.cut_submersive i t hx h₁ h₂

/-- The coordinates and parameter of a point of a fibre. -/
abbrev point (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (j + 1 + n))) (s : ExtSimplex l) :
    (Fin (j + 1 + n) → ℝ) × ExtSimplex l :=
  (fun i => v (Sum.inr i), s)

/-- The equations of a member. -/
theorem exists_isLocalEquation_fibre (s : ExtSimplex l)
    {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (j + 1 + n))} (hv : v ∈ fibre H.carrier s) :
    ∃ F : EuclideanSpace ℝ (Fin 0 ⊕ Fin (j + 1 + n)) → Fin (0 + (j + 1)) → ℝ,
      IsLocalEquation (fibre H.carrier s) v F ∧ tangentSpace (fibre H.carrier s) v =
        (fixedPlane j n ⊔ ℝ ∙ planeVector (planeGradient H.eqn (point v s)))ᗮ := by
  let C : EuclideanSpace ℝ (Fin 0 ⊕ Fin (j + 1 + n)) →L[ℝ] (Fin (j + 1 + n) → ℝ) :=
    ContinuousLinearMap.pi fun i => EuclideanSpace.proj (Sum.inr i)
  let D := fderiv ℝ H.eqn ((point v s).1, s.1)
  have hfr : finrank ℝ ((Fin j → ℝ) × ℝ) = finrank ℝ (Fin (0 + (j + 1)) → ℝ) := by simp
  let φ := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) hfr
  let f : EuclideanSpace ℝ (Fin 0 ⊕ Fin (j + 1 + n)) → (Fin j → ℝ) × ℝ :=
    fun w => (fixedMap j n w, H.eqn (C w, s.1))
  have hf' : HasFDerivAt f ((fixedMap j n).prod ((D.comp (ContinuousLinearMap.inl ℝ _ _)).comp C))
      v :=
    (fixedMap j n).hasFDerivAt.prodMk (by
      have h₁ : HasFDerivAt H.eqn D (C v, s.1) :=
        (H.contDiff_eqn.differentiable (by simp) ((point v s).1, s.1)).hasFDerivAt
      exact (HasFDerivAt.comp (g := H.eqn) (C v) h₁ (hasFDerivAt_prodMk_left (C v) s.1)).comp v
        C.hasFDerivAt)
  have hd : fderiv ℝ (φ ∘ f) v = (φ : (Fin j → ℝ) × ℝ →L[ℝ] Fin (0 + (j + 1)) → ℝ).comp
      ((fixedMap j n).prod ((D.comp (ContinuousLinearMap.inl ℝ _ _)).comp C)) :=
    (φ.hasFDerivAt.comp v hf').fderiv
  obtain ⟨a, hja, hga⟩ := H.exists_gradient_ne_zero (point v s) hv
  have hF : IsLocalEquation (fibre H.carrier s) v (φ ∘ f) := by
    refine ⟨φ.contDiff.comp ((fixedMap j n).contDiff.prodMk
      (H.contDiff_eqn.comp (C.contDiff.prodMk contDiff_const))), ?_,
      {w | (fun i => w (Sum.inr i), s) ∈ boxFamily H.I}, isOpen_setOf_mem_boxFamily 0 H.I s,
      hv.2.2, Set.ext fun w => ⟨fun hw => ⟨?_, hw.2⟩, fun hw => ⟨?_, hw.2⟩⟩⟩
    · rw [hd]
      refine φ.surjective.comp ?_
      rintro ⟨u, c⟩
      let w : Fin (j + 1 + n) → ℝ := fun i => if h : (i : ℕ) < j then u ⟨i, h⟩ else 0
      let r := (c - D (w, 0)) / gradient H.eqn (point v s) a
      refine ⟨planeVector (w + r • Pi.single a 1), Prod.ext (funext fun b => ?_) ?_⟩
      · have hb : fixedAxis b ≠ a := Fin.ne_of_val_ne (by simp; omega)
        simp [fixedMap, planeVector, w, hb]
      · show D (w + r • Pi.single a 1, 0) = c
        rw [show ((w + r • Pi.single a 1, 0) : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ)) =
          (w, 0) + r • ((Pi.single a 1, 0) : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ)) by simp,
          map_add, map_smul]
        change _ + r * gradient H.eqn (point v s) a = c
        simp [r, div_mul_cancel₀ _ hga]
    · show φ (f w) = 0
      rw [show f w = 0 from Prod.ext (funext hw.1.1) hw.1.2.1, map_zero]
    · have h : f w = 0 := φ.injective ((show φ (f w) = 0 from hw.1).trans (map_zero φ).symm)
      exact ⟨fun b => congrFun (congrArg Prod.fst h) b, congrArg Prod.snd h, hw.2⟩
  refine ⟨_, hF, ?_⟩
  rw [tangentSpace_eq_ker hF hv, hd]
  ext w
  rw [← Submodule.inf_orthogonal, Submodule.mem_inf, mem_orthogonal_fixedPlane,
    Submodule.mem_orthogonal_singleton_iff_inner_right]
  have hinner : (∀ b : Fin j, w (Sum.inr (fixedAxis b)) = 0) →
      ⟪planeVector (planeGradient H.eqn (point v s)), w⟫ = D (C w, 0) := fun hw0 => by
    rw [show D (C w, 0) = _ from H.fderiv_apply (point v s) (C w)]
    simp only [PiLp.inner_apply, Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty,
      zero_add, planeVector, Sum.elim_inr, RCLike.inner_apply, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_or_ge (i : ℕ) j with h | h
    · have h' := hw0 ⟨i, h⟩
      rw [show fixedAxis (n := n) ⟨i, h⟩ = i from Fin.ext rfl] at h'
      simp [C, h']
    · simp [C, planeGradient, h]
  rw [LinearMap.mem_ker]
  constructor
  · intro hw
    have h : ((fixedMap j n).prod ((D.comp (ContinuousLinearMap.inl ℝ _ _)).comp C)) w = 0 :=
      φ.injective (hw.trans (map_zero φ).symm)
    have hw0 : ∀ b, w (Sum.inr (fixedAxis b)) = 0 := fun b => congrFun (congrArg Prod.fst h) b
    exact ⟨hw0, (hinner hw0).trans (congrArg Prod.snd h)⟩
  · rintro ⟨hw0, hw⟩
    show φ (((fixedMap j n).prod ((D.comp (ContinuousLinearMap.inl ℝ _ _)).comp C)) w) = 0
    rw [show ((fixedMap j n).prod ((D.comp (ContinuousLinearMap.inl ℝ _ _)).comp C)) w = 0 from
      Prod.ext (funext hw0) ((hinner hw0).symm.trans hw), map_zero]

/-- Selected intervals of an equation. -/
def reindex (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) : Equation j n l K' where
  I i := (H.I i).reindex (g i)
  eqn := H.eqn
  contDiff_eqn := H.contDiff_eqn
  exists_gradient_ne_zero q hq :=
    H.exists_gradient_ne_zero q ⟨hq.1, hq.2.1, boxFamily_reindex_subset H.I g hq.2.2⟩
  cut q hq i t := H.cut q ⟨hq.1, hq.2.1, boxFamily_reindex_subset H.I g hq.2.2⟩ i (g i t)

/-- The reindexing of the family is the family of the selected intervals. -/
theorem reindex_toBord (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) :
    H.toBord.reindex g = (H.reindex g).toBord :=
  PBordSimplex.ext rfl (Set.ext fun x =>
    ⟨fun h => ⟨(show IsZero H.I H.eqn x.2 from h.1).1, (show IsZero H.I H.eqn x.2 from h.1).2.1,
      h.2⟩, fun h => ⟨(show IsZero H.I H.eqn x.2 from
        ⟨(show IsZero _ _ x.2 from h).1, (show IsZero _ _ x.2 from h).2.1,
          boxFamily_reindex_subset H.I g (show IsZero _ _ x.2 from h).2.2⟩),
            (show IsZero _ _ x.2 from h).2.2⟩⟩)

end Equation

namespace Hypersurface

open Equation (point)

variable {K K' : Fin (j + 1 + n) → ℕ} (H : Hypersurface j n l K)

/-- The turning vectors start at the gradient along the plane. -/
theorem line_zero_eq {q : (Fin (j + 1 + n) → ℝ) × ExtSimplex l} (hq : IsZero H.I H.eqn q) :
    H.line (q, 0) = planeGradient H.eqn q := by
  funext i
  rcases lt_or_ge (i : ℕ) j with h | h
  · rw [planeGradient, if_neg (not_le.2 h)]
    exact H.line_fixed (q, 0) ⟨i, h⟩
  · rw [planeGradient, if_pos h, H.line_zero q hq i h]

/-- The turning vector at a point of a fibre, orthogonal to the fixed axes. -/
def turn (p : {q : EuclideanSpace ℝ (Fin 0 ⊕ Fin (j + 1 + n)) × ExtSimplex l //
    q.1 ∈ fibre H.carrier q.2} × unitInterval) :
    {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (j + 1 + n)) // v ∈ (fixedPlane j n)ᗮ ∧ v ≠ 0} :=
  ⟨planeVector (H.line (point p.1.1.1 p.1.1.2, p.2)),
    mem_orthogonal_fixedPlane.2 fun a => H.line_fixed _ a, fun h => H.line_ne_zero _ p.1.2 p.2
      (funext fun i => congrArg (fun v => v (Sum.inr i)) h)⟩

/-- The turning vectors are continuous. -/
theorem continuous_turn : Continuous H.turn :=
  ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => i.rec (fun a => a.elim0) fun i =>
    (continuous_apply i).comp (H.continuous_line.comp (((continuous_pi fun b =>
      (PiLp.continuous_apply 2 _ (Sum.inr b)).comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))).prodMk
        continuous_snd)))).subtype_mk _

/-- The dimension of the normal planes. -/
theorem finrank_normal : finrank ℝ (fixedPlane j n) + 1 = 0 + (j + 1) := by
  rw [finrank_fixedPlane, zero_add]

/-- **The framed tangle cut out by the equation.** -/
def toTang : TangSimplex 0 (j + 1) n K l where
  toPBordSimplex := H.toBord
  framing s := Framing.ofEuclidean
    (fun v hv => (H.exists_isLocalEquation_fibre s hv).imp fun _ h => h.1)
    (fun v t => addLinePlane finrank_normal (H.turn (⟨(v.1, s), v.2⟩, t)))
    ((continuous_addLinePlane finrank_normal).comp (H.continuous_turn.comp
      ((((continuous_subtype_val.comp continuous_fst).prodMk continuous_const).subtype_mk _).prodMk
        continuous_snd)))
    (fun v => by
      obtain ⟨F, -, hT⟩ := H.exists_isLocalEquation_fibre s v.2
      rw [← H.line_zero_eq (q := point v.1 s) v.2] at hT
      exact (toSubmodule_addLinePlane _ _).trans ((congrArg Submodule.orthogonal hT).trans
        (Submodule.orthogonal_orthogonal _)).symm)
    fun v => (toSubmodule_addLinePlane _ _).trans (by
      show fixedPlane j n ⊔ ℝ ∙ planeVector (H.line (point v.1 s, 1)) = _
      rw [H.line_one _ v.2, fixedPlane_sup_axis])
  continuous_framing := (continuous_addLinePlane finrank_normal).comp H.continuous_turn

/-- Selected intervals of a hypersurface. -/
def reindex (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) : Hypersurface j n l K' where
  toEquation := H.toEquation.reindex g
  line := H.line
  continuous_line := H.continuous_line
  line_fixed := H.line_fixed
  line_ne_zero q hq := H.line_ne_zero q ⟨hq.1, hq.2.1, boxFamily_reindex_subset H.I g hq.2.2⟩
  line_zero q hq := H.line_zero q ⟨hq.1, hq.2.1, boxFamily_reindex_subset H.I g hq.2.2⟩
  line_one q hq := H.line_one q ⟨hq.1, hq.2.1, boxFamily_reindex_subset H.I g hq.2.2⟩

/-- The reindexing of the tangle is the tangle of the selected intervals. -/
theorem reindex_toTang (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) :
    H.toTang.reindex g = (H.reindex g).toTang :=
  TangSimplex.ext_framing (H.toEquation.reindex_toBord g) fun _ _ _ _ _ => rfl

end Hypersurface

end TangleGeneral.Values
