import Canon.Lemmas.AlgebraicTopology.CodiscreteSSet
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.Planar
import Canon.TangleGeneral.Values.Proofs.Three
import Canon.Tangle.Higher.Tang

/-!
# Families of planar members read in three directions

Intervals in three directions and a function on the plane of the first two, both depending on a
point of a vector space of parameters, give at each tuple of parameters a family of tangles over
the extended simplex, the parameters being interpolated affinely.  The earlier directions carry
nested intervals.  These families are natural in the intervals selected in the three directions.

## Main definitions

* `TangleGeneral.Values.solidLevel j p`: the three directions in those of the tangles.
* `TangleGeneral.Values.SolidGrid E K`: intervals depending on parameters.
* `TangleGeneral.Values.IsSolidModel G q`: the conditions.
* `TangleGeneral.Values.IsSolidModel.member`: the map from tuples of parameters to tangles.

## Main results

* `TangleGeneral.Values.IsSolidModel.member_map`: selecting intervals.
-/

open CategoryTheory Opposite Set Function HigherBord HigherTangle
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

/-! ### The three directions -/

/-- The directions of a tangle are three and the earlier ones. -/
theorem solidLevel_count (j p : ℕ) : j + 1 + (p + 2) = j + p + 3 := by omega

/-- The last three of the directions of `(p + 2)`-dimensional tangles, the others at `[1]`. -/
def solidLevel (j p : ℕ) :
    (Fin 3 → SimplexCategory) ⥤ (Fin (j + 1 + (p + 2)) → SimplexCategory) :=
  solidIndex (j + p) ⋙ Pi.comap (fun _ ↦ SimplexCategory) (Fin.cast (solidLevel_count j p))

/-- The distance of the nested intervals at a depth before the three directions. -/
def squareFar (p d : ℕ) : ℝ := 400 * (2 * ((p : ℝ) + 1)) ^ d

/-- It is at least four hundred. -/
theorem le_squareFar (p d : ℕ) : 400 ≤ squareFar p d :=
  le_mul_of_one_le_right (by norm_num)
    (one_le_pow₀ (by linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]))

/-- It is positive. -/
theorem squareFar_pos (p d : ℕ) : 0 < squareFar p d := by linarith [le_squareFar p d]

/-- Each distance beats the earlier ones. -/
theorem sum_sq_squareFar_le {p : ℕ} (a : Fin p) :
    ∑ b ∈ Finset.univ.filter (a < ·), (2 * squareFar p (p - (b : Fin p))) ^ 2 ≤
      squareFar p (p - a) ^ 2 / 4 := by
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hb : ∀ b ∈ Finset.univ.filter (a < ·), (2 * squareFar p (p - (b : Fin p))) ^ 2 ≤
      squareFar p (p - a) ^ 2 / ((p : ℝ) + 1) ^ 2 := fun b hb ↦ by
    have hab : (a : ℕ) < b := (Finset.mem_filter.1 hb).2
    have hle : (2 * ((p : ℝ) + 1)) ^ (p - (b : ℕ) + 1) ≤ (2 * ((p : ℝ) + 1)) ^ (p - (a : ℕ)) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    rw [le_div_iff₀ (by positivity), ← mul_pow]
    refine pow_le_pow_left₀ (by unfold squareFar; positivity) ?_ 2
    simp only [squareFar]
    rw [pow_succ] at hle
    linarith
  refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
  rw [nsmul_eq_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
  have hc : (((Finset.univ.filter (a < ·)).card : ℕ) : ℝ) ≤ p := by
    exact_mod_cast (Finset.card_le_univ _).trans (Fintype.card_fin p).le
  nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (squareFar p (p - a))),
    mul_nonneg (sq_nonneg ((p : ℝ) - 1)) (sq_nonneg (squareFar p (p - a)))]

/-- Two intervals at distance `d` on the two sides of zero. -/
def squareIntervals (k l : ℕ) (d : ℝ) (hd : 0 < d) : IntSimplex k l where
  a t _ := if (t : ℕ) = 0 then -(2 * d) else d
  b t _ := if (t : ℕ) = 0 then -d else 2 * d
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt _ _ := by split_ifs <;> linarith
  a_mono t t' h _ := by
    have := Fin.le_def.1 h
    split_ifs <;> first | omega | linarith
  b_mono t t' h _ := by
    have := Fin.le_def.1 h
    split_ifs <;> first | omega | linarith

variable {p l m : ℕ} {K K' : Fin 3 → SimplexCategory}

/-- The intervals of the last three directions with given ones at each depth before them. -/
def nestedIntervals (side : ℕ → IntSimplex 1 l) (D : ∀ r, IntSimplex (K r).len l) :
    ∀ (J : ℕ) (i : Fin (J + 3)), IntSimplex ((solidIndex J).obj K i).len l
  | 0 => D
  | J + 1 => Fin.cases (motive := fun i ↦ IntSimplex ((solidIndex (J + 1)).obj K i).len l)
      (side (J + 1)) (nestedIntervals side D J)

variable (side : ℕ → IntSimplex 1 l)

/-- Selecting intervals in the three directions. -/
theorem nestedIntervals_reindex (D : ∀ r, IntSimplex (K r).len l) (θ : K' ⟶ K) (J : ℕ) :
    ∀ i : Fin (J + 3),
      (nestedIntervals side D J i).reindex ((solidIndex J).map θ i).toOrderHom =
        nestedIntervals side (fun r ↦ (D r).reindex (θ r).toOrderHom) J i := by
  induction J with
  | zero => exact fun _ ↦ rfl
  | succ J ih =>
    intro i
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact ih i

/-- Pulling back along maps of simplices. -/
theorem nestedIntervals_spatial (D : ∀ r, IntSimplex (K r).len l)
    (f : Fin (m + 1) → Fin (l + 1)) (J : ℕ) : ∀ i : Fin (J + 3),
      (nestedIntervals side D J i).spatial f =
        nestedIntervals (fun d ↦ (side d).spatial f) (fun r ↦ (D r).spatial f) J i := by
  induction J with
  | zero => exact fun _ ↦ rfl
  | succ J ih =>
    intro i
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact ih i

/-- Before the three directions the intervals are those of the depth. -/
theorem nestedIntervals_side (D : ∀ r, IntSimplex (K r).len l) (J : ℕ) :
    ∀ i : Fin (J + 3), (i : ℕ) < J → ∀ t : Fin (((solidIndex J).obj K i).len + 1),
      ∃ x : Fin 2, (x : ℕ) = t ∧
      (nestedIntervals side D J i).a t = (side (J - i)).a x ∧
        (nestedIntervals side D J i).b t = (side (J - i)).b x := by
  induction J with
  | zero => exact fun _ h ↦ absurd h (Nat.not_lt_zero _)
  | succ J ih =>
    intro i h t
    induction i using Fin.cases with
    | zero => exact ⟨t, rfl, rfl, rfl⟩
    | succ i =>
      simp only [Fin.val_succ, Nat.add_sub_add_right]
      exact ih i (by simpa using h) t

/-- Those of the three directions are kept. -/
theorem nestedIntervals_last (D : ∀ r, IntSimplex (K r).len l) (J : ℕ) :
    ∀ (i : Fin (J + 3)) (r : Fin 3), (i : ℕ) = J + r →
      ((nestedIntervals side D J i).a 0 = (D r).a 0 ∧
        (nestedIntervals side D J i).b (Fin.last _) = (D r).b (Fin.last _)) ∧
      ∀ t : Fin (((solidIndex J).obj K i).len + 1), ∃ x : Fin ((K r).len + 1), (x : ℕ) = t ∧
        (nestedIntervals side D J i).a t = (D r).a x ∧
          (nestedIntervals side D J i).b t = (D r).b x := by
  induction J with
  | zero =>
    intro i r h
    obtain rfl : i = r := Fin.ext (h.trans (Nat.zero_add _))
    exact ⟨⟨rfl, rfl⟩, fun t ↦ ⟨t, rfl, rfl, rfl⟩⟩
  | succ J ih =>
    intro i r h
    induction i using Fin.cases with
    | zero => exact absurd h (by simp; omega)
    | succ i => exact ih i r (by simp at h; omega)

/-- The intervals of the last three directions with far ones before them. -/
def solidIntervals (p : ℕ) (D : ∀ r, IntSimplex (K r).len l) :
    ∀ (J : ℕ) (i : Fin (J + 3)), IntSimplex ((solidIndex J).obj K i).len l :=
  nestedIntervals (fun d ↦ squareIntervals 1 l (squareFar p d) (squareFar_pos p d)) D

/-- Selecting intervals in the three directions. -/
theorem solidIntervals_reindex (D : ∀ r, IntSimplex (K r).len l) (θ : K' ⟶ K) (J : ℕ)
    (i : Fin (J + 3)) :
    (solidIntervals p D J i).reindex ((solidIndex J).map θ i).toOrderHom =
      solidIntervals p (fun r ↦ (D r).reindex (θ r).toOrderHom) J i :=
  nestedIntervals_reindex _ D θ J i

/-- Pulling back along maps of simplices. -/
theorem solidIntervals_spatial (D : ∀ r, IntSimplex (K r).len l) (f : Fin (m + 1) → Fin (l + 1))
    (J : ℕ) (i : Fin (J + 3)) :
    (solidIntervals p D J i).spatial f = solidIntervals p (fun r ↦ (D r).spatial f) J i :=
  nestedIntervals_spatial _ D f J i

/-- Before the three directions the intervals are nested far out. -/
theorem solidIntervals_far (D : ∀ r, IntSimplex (K r).len l) (J : ℕ) :
    ∀ i : Fin (J + 3), (i : ℕ) < J → ∀ t s,
      -(2 * squareFar p (J - i)) ≤ (solidIntervals p D J i).a t s ∧
        (solidIntervals p D J i).b t s ≤ 2 * squareFar p (J - i) ∧
        ((solidIntervals p D J i).b t s ≤ -squareFar p (J - i) ∨
          squareFar p (J - i) ≤ (solidIntervals p D J i).a t s) := by
  intro i h t s
  obtain ⟨x, -, e₁, e₂⟩ := nestedIntervals_side
    (fun d ↦ squareIntervals 1 l (squareFar p d) (squareFar_pos p d)) D J i h t
  have hd := squareFar_pos p (J - i)
  rw [solidIntervals, e₁, e₂]
  change -(2 * squareFar p (J - i)) ≤ (ite _ _ _ : ℝ) ∧
    (ite _ _ _ : ℝ) ≤ 2 * squareFar p (J - i) ∧
    ((ite _ _ _ : ℝ) ≤ -squareFar p (J - i) ∨ squareFar p (J - i) ≤ (ite _ _ _ : ℝ))
  split_ifs
  exacts [⟨le_rfl, by linarith, Or.inl le_rfl⟩, ⟨by linarith, le_rfl, Or.inr le_rfl⟩]

/-- The intervals of the three directions are kept. -/
theorem solidIntervals_last (D : ∀ r, IntSimplex (K r).len l) (J : ℕ) :
    ∀ (i : Fin (J + 3)) (r : Fin 3), (i : ℕ) = J + r →
      ((solidIntervals p D J i).a 0 = (D r).a 0 ∧
        (solidIntervals p D J i).b (Fin.last _) = (D r).b (Fin.last _)) ∧
      ∀ y, ∃ x, (solidIntervals p D J i).a y = (D r).a x ∧
        (solidIntervals p D J i).b y = (D r).b x := by
  intro i r h
  obtain ⟨he, ht⟩ := nestedIntervals_last
    (fun d ↦ squareIntervals 1 l (squareFar p d) (squareFar_pos p d)) D J i r h
  exact ⟨he, fun t ↦ let ⟨x, _, hx⟩ := ht t; ⟨x, hx⟩⟩

/-! ### Parameters -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The point interpolated from a tuple of parameters. -/
def interpolate (v : Fin (l + 1) → E) : (Fin (l + 1) → ℝ) →L[ℝ] E :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (v i)

/-- It is the combination of the parameters. -/
theorem interpolate_apply (v : Fin (l + 1) → E) (s : Fin (l + 1) → ℝ) :
    interpolate v s = ∑ i, s i • v i := by
  simp [interpolate]

/-- A tuple of vertices of parameters interpolates along the map of simplices. -/
theorem interpolate_pushforward (v : Fin (l + 1) → E) (f : Fin (m + 1) → Fin (l + 1))
    (s : Fin (m + 1) → ℝ) :
    interpolate v (ExtSimplex.pushforward f s) = interpolate (v ∘ f) s := by
  simp only [interpolate_apply, ExtSimplex.pushforward, ContinuousLinearMap.coe_pi',
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply, Finset.sum_smul]
  refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a ha ↦ ?_).trans
    (Finset.sum_fiberwise _ f _)
  rw [Function.comp_apply, (Finset.mem_filter.1 ha).2]

/-- An affine map is a linear one and a translation. -/
theorem apply_eq_contLinear_add (φ : E →ᴬ[ℝ] F) (x : E) : φ x = φ.contLinear x + φ 0 := by
  have h := φ.contLinear_map_vsub x 0
  simp only [vsub_eq_sub, sub_zero] at h
  rw [h, sub_add_cancel]

/-- An affine map is smooth. -/
theorem contDiff_affine (φ : E →ᴬ[ℝ] F) : ContDiff ℝ ∞ φ := by
  rw [show (φ : E → F) = fun x ↦ φ.contLinear x + φ 0 from funext (apply_eq_contLinear_add φ)]
  exact φ.contLinear.contDiff.add contDiff_const

/-- Affine maps commute with interpolation on the extended simplex. -/
theorem interpolate_comp (φ : E →ᴬ[ℝ] F) (v : Fin (l + 1) → E) (s : ExtSimplex l) :
    φ (interpolate v s.1) = interpolate (φ ∘ v) s.1 := by
  rw [interpolate_apply, interpolate_apply, apply_eq_contLinear_add, map_sum]
  calc _ = ∑ i, s.1 i • φ.contLinear (v i) + (∑ i, s.1 i) • φ 0 := by
        rw [s.2, one_smul]
        simp only [map_smul]
    _ = _ := by
      rw [Finset.sum_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← smul_add, ← apply_eq_contLinear_add]
      rfl

/-- Intervals in three directions depending smoothly on a parameter. -/
structure SolidGrid (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Fin 3 → SimplexCategory) where
  /-- The left ends. -/
  lo : ∀ r, Fin ((K r).len + 1) → E → ℝ
  /-- The right ends. -/
  hi : ∀ r, Fin ((K r).len + 1) → E → ℝ
  /-- The left ends are smooth. -/
  contDiff_lo : ∀ r y, ContDiff ℝ ∞ (lo r y)
  /-- The right ends are smooth. -/
  contDiff_hi : ∀ r y, ContDiff ℝ ∞ (hi r y)
  /-- The intervals are nondegenerate. -/
  lo_lt_hi : ∀ r y p, lo r y p < hi r y p
  /-- The left ends increase. -/
  monotone_lo : ∀ r p, Monotone fun y ↦ lo r y p
  /-- The right ends increase. -/
  monotone_hi : ∀ r p, Monotone fun y ↦ hi r y p

namespace SolidGrid

variable (G : SolidGrid E K)

/-- The intervals over a tuple of parameters. -/
def pull (v : Fin (l + 1) → E) (r : Fin 3) : IntSimplex (K r).len l where
  a y s := G.lo r y (interpolate v s.1)
  b y s := G.hi r y (interpolate v s.1)
  smooth_a y := ⟨fun s ↦ G.lo r y (interpolate v s),
    (G.contDiff_lo r y).comp (interpolate v).contDiff, fun _ ↦ rfl⟩
  smooth_b y := ⟨fun s ↦ G.hi r y (interpolate v s),
    (G.contDiff_hi r y).comp (interpolate v).contDiff, fun _ ↦ rfl⟩
  lt y _ := G.lo_lt_hi r y _
  a_mono _ _ h _ := G.monotone_lo r _ h
  b_mono _ _ h _ := G.monotone_hi r _ h

/-- Selected intervals. -/
def reindex (θ : K' ⟶ K) : SolidGrid E K' where
  lo r y := G.lo r ((θ r).toOrderHom y)
  hi r y := G.hi r ((θ r).toOrderHom y)
  contDiff_lo r _ := G.contDiff_lo r _
  contDiff_hi r _ := G.contDiff_hi r _
  lo_lt_hi r _ := G.lo_lt_hi r _
  monotone_lo r p := (G.monotone_lo r p).comp (θ r).toOrderHom.monotone
  monotone_hi r p := (G.monotone_hi r p).comp (θ r).toOrderHom.monotone

/-- The intervals along an affine map of parameters. -/
def comap (φ : F →ᴬ[ℝ] E) : SolidGrid F K where
  lo r y p := G.lo r y (φ p)
  hi r y p := G.hi r y (φ p)
  contDiff_lo r y := (G.contDiff_lo r y).comp (contDiff_affine φ)
  contDiff_hi r y := (G.contDiff_hi r y).comp (contDiff_affine φ)
  lo_lt_hi r y _ := G.lo_lt_hi r y _
  monotone_lo r p := G.monotone_lo r (φ p)
  monotone_hi r p := G.monotone_hi r (φ p)

/-- The span of the intervals of a direction. -/
abbrev span (r : Fin 3) (p : E) : Set ℝ :=
  Ioo (G.lo r 0 p) (G.hi r (Fin.last _) p)

/-- An interval of a direction. -/
abbrev interval (r : Fin 3) (y : Fin ((K r).len + 1)) (p : E) : Set ℝ :=
  Icc (G.lo r y p) (G.hi r y p)

/-- The span of the plane. -/
def box (p : E) : Set (Fin 2 → ℝ) :=
  {z | ∀ r : Fin 2, z r ∈ G.span r.castSucc p}

end SolidGrid

/-- The conditions for intervals and a function on the plane to give tangles. -/
structure IsSolidModel (G : SolidGrid E K) (q : (Fin 2 → ℝ) × E → ℝ) : Prop where
  /-- The function is smooth. -/
  smooth : ContDiff ℝ ∞ q
  /-- It is bounded on the span of the plane. -/
  bound : ∀ p, ∀ z ∈ G.box p, |q (z, p)| ≤ 400
  /-- The intervals of the last direction are near zero. -/
  window : ∀ p, -1 ≤ G.lo 2 0 p ∧ G.hi 2 (Fin.last _) p ≤ 1
  /-- Over those of the first direction the values avoid the window. -/
  first_plane : ∀ y p, ∀ z ∈ G.box p, z 0 ∈ G.interval 0 y p → q (z, p) ∉ G.span 2 p
  /-- Over those of the second the values critical along the first avoid it. -/
  second_plane : ∀ y p, ∀ z ∈ G.box p, z 1 ∈ G.interval 1 y p →
    fderiv ℝ q (z, p) (Pi.single 0 1, 0) = 0 → q (z, p) ∉ G.span 2 p
  /-- Critical values avoid the intervals of the last direction. -/
  critical : ∀ y p, ∀ z ∈ G.box p, (∀ r, fderiv ℝ q (z, p) (Pi.single r 1, 0) = 0) →
    q (z, p) ∉ G.interval 2 y p

namespace IsSolidModel

variable {j : ℕ} {G : SolidGrid E K} {q : (Fin 2 → ℝ) × E → ℝ}

/-- Selecting intervals keeps models. -/
theorem reindex (h : IsSolidModel G q) (θ : K' ⟶ K) : IsSolidModel (G.reindex θ) q := by
  have hspan : ∀ r p, (G.reindex θ).span r p ⊆ G.span r p := fun r p x hx ↦
    ⟨(G.monotone_lo r p (Fin.zero_le _)).trans_lt hx.1,
      hx.2.trans_le (G.monotone_hi r p (Fin.le_last _))⟩
  have hbox : ∀ p, (G.reindex θ).box p ⊆ G.box p := fun p z hz r ↦ hspan _ p (hz r)
  exact
    { smooth := h.smooth
      bound := fun p z hz ↦ h.bound p z (hbox p hz)
      window := fun p ↦ ⟨(h.window p).1.trans (G.monotone_lo 2 p (Fin.zero_le _)),
        (G.monotone_hi 2 p (Fin.le_last _)).trans (h.window p).2⟩
      first_plane := fun y p z hz hy hq ↦
        h.first_plane _ p z (hbox p hz) hy (hspan 2 p hq)
      second_plane := fun y p z hz hy hd hq ↦
        h.second_plane _ p z (hbox p hz) hy hd (hspan 2 p hq)
      critical := fun y p z hz hd ↦ h.critical _ p z (hbox p hz) hd }

/-- The derivative along the plane of the function pulled back. -/
theorem fderiv_pull {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (hq : ContDiff ℝ ∞ q) {g : E' → E} (hg : ContDiff ℝ ∞ g) (z : Fin 2 → ℝ) (s : E')
    (w : Fin 2 → ℝ) :
    fderiv ℝ (fun x : (Fin 2 → ℝ) × E' ↦ q (x.1, g x.2)) (z, s) (w, 0) =
      fderiv ℝ q (z, g s) (w, 0) := by
  have h : HasFDerivAt (fun x : (Fin 2 → ℝ) × E' ↦ q (x.1, g x.2)) _ (z, s) :=
    (hq.differentiable (by simp) (z, g s)).hasFDerivAt.comp (z, s)
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := (z, s))).prodMk
        ((hg.differentiable (by simp) s).hasFDerivAt.comp (z, s) hasFDerivAt_snd))
  rw [h.fderiv]
  simp

/-- Models along affine maps of parameters. -/
theorem comap (h : IsSolidModel G q) (φ : F →ᴬ[ℝ] E) :
    IsSolidModel (G.comap φ) fun x ↦ q (x.1, φ x.2) where
  smooth := h.smooth.comp (contDiff_fst.prodMk ((contDiff_affine φ).comp contDiff_snd))
  bound p := h.bound (φ p)
  window p := h.window (φ p)
  first_plane y p := h.first_plane y (φ p)
  second_plane y p z hz hy hd :=
    h.second_plane y (φ p) z hz hy ((fderiv_pull h.smooth (contDiff_affine φ) z p _).symm.trans hd)
  critical y p z hz hd :=
    h.critical y (φ p) z hz fun r ↦
      (fderiv_pull h.smooth (contDiff_affine φ) z p _).symm.trans (hd r)

/-- The intervals of a tuple of parameters in the directions of the tangles. -/
def levelIntervals (G : SolidGrid E K) (j p : ℕ) (v : Fin (l + 1) → E)
    (i : Fin (j + 1 + (p + 2))) : IntSimplex ((solidLevel j p).obj K i).len l :=
  solidIntervals p (G.pull v) (j + p) (Fin.cast (solidLevel_count j p) i)

variable (ε : Fin p → ℝ)

/-- A tuple of parameters gives a planar height. -/
theorem isPlanar (h : IsSolidModel G q) (hε : ∀ a, |ε a| = 1) (v : Fin (l + 1) → E) :
    IsPlanar (levelIntervals G j p v) ε fun x ↦ q (x.1, interpolate v x.2) := by
  have hlast : ∀ (i : Fin (j + 1 + (p + 2))) (r : Fin 3), (i : ℕ) = j + p + r →
      (∀ s, axisSpan (levelIntervals G j p v) i s = G.span r (interpolate v s.1)) ∧
      ∀ t s, ∃ y, axisInterval (levelIntervals G j p v) i t s =
        G.interval r y (interpolate v s.1) := fun i r hir ↦ by
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ :=
      solidIntervals_last (p := p) (G.pull v) (j + p) (Fin.cast (solidLevel_count j p) i) r
        (by simpa using hir)
    refine ⟨fun s ↦ ?_, fun t s ↦ ?_⟩
    · exact congrArg₂ Ioo (congrFun h₁ s) (congrFun h₂ s)
    · obtain ⟨y, e₁, e₂⟩ := h₃ t
      exact ⟨y, congrArg₂ Icc (congrFun e₁ s) (congrFun e₂ s)⟩
  have hfar : ∀ i : Fin (j + 1 + (p + 2)), (i : ℕ) < j + p → ∀ t s,
      -(2 * squareFar p (j + p - i)) ≤ (levelIntervals G j p v i).a t s ∧
      (levelIntervals G j p v i).b t s ≤ 2 * squareFar p (j + p - i) ∧
      ((levelIntervals G j p v i).b t s ≤ -squareFar p (j + p - i) ∨
        squareFar p (j + p - i) ≤ (levelIntervals G j p v i).a t s) := fun i hi ↦
    solidIntervals_far (p := p) (G.pull v) (j + p) (Fin.cast (solidLevel_count j p) i) hi
  have hz₀ := hlast (horizontalAxis j (Fin.natAdd p 0)) 0 (by simp [horizontalAxis])
  have hz₁ := hlast (horizontalAxis j (Fin.natAdd p 1)) 1 (by simp [horizontalAxis]; omega)
  have htop := hlast (topAxis j (p + 2)) 2 (by simp [topAxis]; omega)
  have hbox : ∀ s : ExtSimplex l, ∀ z ∈ planeBox (levelIntervals G j p v) s,
      z ∈ G.box (interpolate v s.1) := fun s z hz ↦
    Fin.forall_fin_two.2 ⟨(hz₀.1 s).le (hz 0), (hz₁.1 s).le (hz 1)⟩
  exact
    { smooth := h.smooth.comp (contDiff_fst.prodMk ((interpolate v).contDiff.comp contDiff_snd))
      sign_ne_zero := fun a e ↦ by simpa [e] using hε a
      fixed := fun i hi t s h0 ↦ by
        have := squareFar_pos p (j + p - i)
        rcases (hfar i (by omega) t s).2.2 with e | e <;> linarith [h0.1, h0.2]
      square := fun a t s z hz x hx h0 hxa hs ↦ by
        have hv : ∀ b : Fin p,
            j + p - (horizontalAxis j (Fin.castAdd 2 b) : Fin (j + 1 + (p + 2))).val = p - b :=
          fun b ↦ by simp [horizontalAxis]; omega
        have hR : ∀ b, |x b| ≤ 2 * squareFar p (p - (b : Fin p)) := fun b ↦ by
          have h₁ := hfar (horizontalAxis j (Fin.castAdd 2 b)) (by simp [horizontalAxis])
          rw [hv] at h₁
          exact abs_le.2 ⟨(h₁ 0 s).1.trans (hx b).1.le, (hx b).2.le.trans (h₁ _ s).2.1⟩
        have hd := (hfar (horizontalAxis j (Fin.castAdd 2 a)) (by simp [horizontalAxis]) t s).2.2
        rw [hv] at hd
        have h400 := le_squareFar p (p - a)
        have hxa' : squareFar p (p - a) ^ 2 ≤ x a ^ 2 := by
          rcases hd with e | e <;> nlinarith [hxa.1, hxa.2]
        have hfar' := square_of_nested (W := 1) hε (h.bound _ z (hbox s z hz)) hR h0
          (by nlinarith [sum_sq_squareFar_le a, hxa', h400])
        obtain ⟨hw₁, hw₂⟩ := h.window (interpolate v s.1)
        rw [htop.1 s] at hs
        rcases le_abs.1 hfar' with e | e
        · exact absurd (hs.2.trans_le hw₂) (by linarith)
        · exact absurd (hw₁.trans_lt hs.1) (by linarith)
      first_plane := fun t s z hz hy hs ↦ by
        obtain ⟨y, e⟩ := hz₀.2 t s
        exact h.first_plane y _ z (hbox s z hz) (e.le hy) ((htop.1 s).le hs)
      second_plane := fun t s z hz hy hd hs ↦ by
        obtain ⟨y, e⟩ := hz₁.2 t s
        exact h.second_plane y _ z (hbox s z hz) (e.le hy)
          ((fderiv_pull h.smooth (interpolate v).contDiff z s.1 _).symm.trans hd)
          ((htop.1 s).le hs)
      critical := fun t s z hz hd hs ↦ by
        obtain ⟨y, e⟩ := htop.2 t s
        exact h.critical y _ z (hbox s z hz)
          (fun r ↦ (fderiv_pull h.smooth (interpolate v).contDiff z s.1 _).symm.trans (hd r))
          (e.le hs) }

/-- The gradient of the equation of a tuple of parameters depends on the interpolated point. -/
theorem planeGradient_pull {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (hq : ContDiff ℝ ∞ q) {q' : (Fin 2 → ℝ) × E' → ℝ} (hq' : ContDiff ℝ ∞ q')
    {v : Fin (l + 1) → E} {v' : Fin (m + 1) → E'} (x : Fin (j + 1 + (p + 2)) → ℝ)
    (s : ExtSimplex l) (s' : ExtSimplex m)
    (hd : ∀ z w, fderiv ℝ q (z, interpolate v s.1) (w, 0) =
      fderiv ℝ q' (z, interpolate v' s'.1) (w, 0)) :
    planeGradient (heightEqn (planarHeight ε fun x ↦ q (x.1, interpolate v x.2))) (x, s) =
      planeGradient (heightEqn (planarHeight ε fun x ↦ q' (x.1, interpolate v' x.2))) (x, s') := by
  have hs : ContDiff ℝ ∞ fun x : (Fin 2 → ℝ) × (Fin (l + 1) → ℝ) ↦
      q (x.1, interpolate v x.2) :=
    hq.comp (contDiff_fst.prodMk ((interpolate v).contDiff.comp contDiff_snd))
  have hs' : ContDiff ℝ ∞ fun x : (Fin 2 → ℝ) × (Fin (m + 1) → ℝ) ↦
      q' (x.1, interpolate v' x.2) :=
    hq'.comp (contDiff_fst.prodMk ((interpolate v').contDiff.comp contDiff_snd))
  funext i
  unfold planeGradient
  split_ifs
  · rw [gradient_heightEqn (contDiff_planarHeight ε hs),
      gradient_heightEqn (contDiff_planarHeight ε hs'), fderiv_planarHeight hs,
      fderiv_planarHeight hs', fderiv_pull hq (interpolate v).contDiff,
      fderiv_pull hq' (interpolate v').contDiff, hd]
  · rfl

/-- **The tangle of a tuple of parameters.** -/
def tangle (h : IsSolidModel G q) (hε : ∀ a, |ε a| = 1) (v : Fin (l + 1) → E) :
    TangSimplex 0 (j + 1) (p + 2) (fun i ↦ ((solidLevel j p).obj K i).len) l :=
  (h.isPlanar (j := j) ε hε v).hypersurface.toTang

/-- Tangles with the same intervals and functions at the corresponding parameters are equal. -/
theorem spatial_tangle_congr {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (h : IsSolidModel G q) {G' : SolidGrid E' K} {q' : (Fin 2 → ℝ) × E' → ℝ}
    (h' : IsSolidModel G' q') (hε : ∀ a, |ε a| = 1) (v : Fin (l + 1) → E)
    (v' : Fin (m + 1) → E') (f : Fin (m + 1) → Fin (l + 1))
    (hlo : ∀ r y (s : ExtSimplex m),
      G.lo r y (interpolate (v ∘ f) s.1) = G'.lo r y (interpolate v' s.1))
    (hhi : ∀ r y (s : ExtSimplex m),
      G.hi r y (interpolate (v ∘ f) s.1) = G'.hi r y (interpolate v' s.1))
    (hq : ∀ z (s : ExtSimplex m),
      q (z, interpolate (v ∘ f) s.1) = q' (z, interpolate v' s.1)) :
    (h.tangle (j := j) ε hε v).spatial f = h'.tangle ε hε v' := by
  have hd : ∀ (z : Fin 2 → ℝ) w (s : ExtSimplex m),
      fderiv ℝ q (z, interpolate v (ExtSimplex.map f s).1) (w, 0) =
        fderiv ℝ q' (z, interpolate v' s.1) (w, 0) := fun z w s ↦ by
    have e₁ : HasFDerivAt (fun z ↦ q (z, interpolate (v ∘ f) s.1)) _ z :=
      (h.smooth.differentiable (by simp) (z, _)).hasFDerivAt.comp z (hasFDerivAt_prodMk_left z _)
    have e₂ : HasFDerivAt (fun z ↦ q' (z, interpolate v' s.1)) _ z :=
      (h'.smooth.differentiable (by simp) (z, _)).hasFDerivAt.comp z (hasFDerivAt_prodMk_left z _)
    have e := congrArg (fun g ↦ fderiv ℝ g z w) (funext fun z ↦ hq z s)
    simp only [e₁.fderiv, e₂.fderiv] at e
    rw [show interpolate v (ExtSimplex.map f s).1 = interpolate (v ∘ f) s.1 from
      interpolate_pushforward v f s.1]
    simpa using e
  have hI : (fun i ↦ (levelIntervals G j p v i).spatial f) = levelIntervals G' j p v' :=
    funext fun i ↦ by
      refine (solidIntervals_spatial (G.pull v) f _ _).trans (congrArg (fun D ↦
        solidIntervals p D (j + p) (Fin.cast (solidLevel_count j p) i)) (funext fun r ↦
          IntSimplex.ext (funext fun y ↦ funext fun s ↦ ?_) (funext fun y ↦ funext fun s ↦ ?_)))
      · exact (congrArg (G.lo r y) (interpolate_pushforward v f s.1)).trans (hlo r y s)
      · exact (congrArg (G.hi r y) (interpolate_pushforward v f s.1)).trans (hhi r y s)
  refine TangSimplex.ext_framing (PBordSimplex.ext hI (Set.ext fun x ↦ ?_)) fun s w hw hw' t ↦ ?_
  · have hbox : (x.2.1, ExtSimplex.map f x.2.2) ∈ boxFamily (levelIntervals G j p v) ↔
        x.2 ∈ boxFamily (levelIntervals G' j p v') := by
      rw [← hI]
      exact Iff.rfl
    have heq : heightEqn (planarHeight ε fun x ↦ q (x.1, interpolate v x.2))
          (x.2.1, (ExtSimplex.map f x.2.2).1) =
        heightEqn (planarHeight ε fun x ↦ q' (x.1, interpolate v' x.2)) (x.2.1, x.2.2.1) := by
      simp only [heightEqn, planarHeight]
      rw [show interpolate v (ExtSimplex.map f x.2.2).1 = interpolate (v ∘ f) x.2.2.1 from
        interpolate_pushforward v f x.2.2.1, hq _ x.2.2]
    exact and_congr Iff.rfl (and_congr (Iff.of_eq (congrArg (· = (0 : ℝ)) heq)) hbox)
  · refine congrArg (addLinePlane Hypersurface.finrank_normal) (Subtype.ext ?_)
    refine congrArg (fun g ↦ planeVector ((1 - (t : ℝ)) • g + (t : ℝ) •
      Pi.single (Fin.castAdd (p + 2) (Fin.last j)) 1)) ?_
    exact planeGradient_pull ε h.smooth h'.smooth _ _ _ fun z w ↦ hd z w s

/-- The intervals of selected vertices. -/
theorem levelIntervals_reindex (θ : K' ⟶ K) (v : Fin (l + 1) → E) :
    (fun i ↦ (levelIntervals G j p v i).reindex ((solidLevel j p).map θ i).toOrderHom) =
      levelIntervals (G.reindex θ) j p v :=
  funext fun _ ↦ solidIntervals_reindex (G.pull v) θ _ _

/-- Selecting intervals of the tangle of a tuple. -/
theorem tangle_reindex (h : IsSolidModel G q) (hε : ∀ a, |ε a| = 1) (θ : K' ⟶ K)
    (v : Fin (l + 1) → E) :
    (h.tangle (j := j) ε hε v).reindex (fun i ↦ ((solidLevel j p).map θ i).toOrderHom) =
      (h.reindex θ).tangle ε hε v := by
  have key : ∀ {I I' : ∀ i, IntSimplex ((solidLevel j p).obj K' i).len l} (_ : I = I')
      {q₀ : (Fin 2 → ℝ) × (Fin (l + 1) → ℝ) → ℝ} (a : IsPlanar I ε q₀) (b : IsPlanar I' ε q₀),
      a.hypersurface.toTang = b.hypersurface.toTang := by
    intro I I' e q₀ a b
    subst e
    rfl
  exact (Hypersurface.reindex_toTang _ _).trans (key (levelIntervals_reindex θ v)
    ((h.isPlanar ε hε v).reindex _) ((h.reindex θ).isPlanar ε hε v))

/-- **The map from tuples of parameters to tangles** read in three directions. -/
def member (h : IsSolidModel G q) (hε : ∀ a, |ε a| = 1) :
    SSet.codisc E ⟶ ((solidLevel j p).op ⋙ Tang 0 (j + 1) (p + 2)).obj (op K) where
  app L := ↾fun v ↦ h.tangle ε hε v
  naturality L L' f := by
    ext v
    exact (spatial_tangle_congr ε h h hε v _ f.unop.toOrderHom (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      fun _ _ ↦ rfl).symm

/-- **Selecting intervals of a member.** -/
theorem member_map (h : IsSolidModel G q) (hε : ∀ a, |ε a| = 1) (θ : K' ⟶ K) :
    h.member (j := j) ε hε ≫ ((solidLevel j p).op ⋙ Tang 0 (j + 1) (p + 2)).map θ.op =
      (h.reindex θ).member ε hε := by
  ext L v
  exact tangle_reindex ε h hε θ v

end IsSolidModel

end TangleGeneral.Values
