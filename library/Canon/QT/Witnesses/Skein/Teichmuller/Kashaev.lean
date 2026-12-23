import Canon.Skein.Teichmuller.Kashaev
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section

namespace QT.Witnesses.Skein.Teichmuller.Kashaev

section Torus

open Set unitInterval CombinatorialTriangulation Real Topology
open scoped Manifold

/-- The torus. -/
abbrev Torus : Type := Circle × Circle

/-- The once-punctured torus `S¹ × S¹ ∖ {(1, 1)}`. -/
def torusPunctured : PuncturedSurface ((𝓡 1).prod (𝓡 1)) Torus where
  punctures := {(1, 1)}
  meets_boundary x hx := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  finrank_eq := by simp [Module.finrank_prod]
  compactSpace := inferInstance
  t2Space := inferInstance

/-- The once-punctured torus: two faces, side `i` of each carrying the edge `i`. -/
abbrev torusΔ : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Fin 2
  side _ i := i
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

/-- `s ↦ e^{2πis}`. -/
def ang (s : ℝ) : Circle := Circle.exp (2 * π * s)

theorem continuous_ang : Continuous ang := Circle.exp.continuous.comp (by fun_prop)

theorem ang_zero : ang 0 = 1 := by simp [ang]

theorem ang_one : ang 1 = 1 := by simp [ang]

theorem ang_eq_iff {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) :
    ang s = ang s' ↔ s = s' ∨ (s = 0 ∧ s' = 1) ∨ (s = 1 ∧ s' = 0) := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have e : s = s' + m := by nlinarith [pi_pos]
    have h1 : (m : ℝ) ≤ 1 := by linarith [hs.2, hs'.1]
    have h2 : -1 ≤ (m : ℝ) := by linarith [hs.1, hs'.2]
    have h1' : m ≤ 1 := by exact_mod_cast h1
    have h2' : -1 ≤ m := by exact_mod_cast h2
    interval_cases m
    · right; left; constructor <;> push_cast at e <;> linarith [hs.1, hs'.2]
    · left; simpa using e
    · right; right; constructor <;> push_cast at e <;> linarith [hs.2, hs'.1]
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [ang_zero, ang_one]
    · rw [ang_zero, ang_one]

theorem ang_eq_one_iff {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ang s = 1 ↔ s = 0 ∨ s = 1 := by
  rw [← ang_zero, ang_eq_iff hs ⟨le_rfl, zero_le_one⟩]
  constructor
  · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
    · exact Or.inl h
    · exact absurd h zero_ne_one
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h, rfl⟩)

theorem exists_ang (a : Circle) : ∃ s ∈ Ico (0 : ℝ) 1, ang s = a := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective a
  refine ⟨Int.fract (θ / (2 * π)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
    Circle.exp_eq_exp.2 ⟨-⌊θ / (2 * π)⌋, ?_⟩⟩
  rw [Int.fract]
  push_cast
  field_simp
  ring

/-- The point of the square hit by the point `x` of face `f`. -/
def sq (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) : ℝ × ℝ :=
  if f = 0 then (x.1 1 + x.1 2, x.1 2) else (x.1 0, 1 - x.1 2)

theorem sq_zero (x : stdSimplex ℝ (Fin 3)) : sq 0 x = (x.1 1 + x.1 2, x.1 2) := rfl

theorem sq_one (x : stdSimplex ℝ (Fin 3)) : sq 1 x = (x.1 0, 1 - x.1 2) := rfl

theorem sum_three (x : stdSimplex ℝ (Fin 3)) : x.1 0 + x.1 1 + x.1 2 = 1 := by
  have := x.2.2
  rwa [Fin.sum_univ_three] at this

/-- The gluing of the two faces onto the torus, vertices included. -/
def torusMap : C(Σ _ : Fin 2, stdSimplex ℝ (Fin 3), Torus) where
  toFun p := (ang (sq p.1 p.2).1, ang (sq p.1 p.2).2)
  continuous_toFun := by
    refine continuous_sigma fun f => ?_
    have hc : ∀ j, Continuous fun x : stdSimplex ℝ (Fin 3) => x.1 j :=
      fun j => (continuous_apply j).comp continuous_subtype_val
    fin_cases f
    · exact (continuous_ang.comp ((hc 1).add (hc 2))).prodMk (continuous_ang.comp (hc 2))
    · exact (continuous_ang.comp (hc 0)).prodMk
        (continuous_ang.comp (continuous_const.sub (hc 2)))

theorem torusMap_apply (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) :
    torusMap ⟨f, x⟩ = (ang (sq f x).1, ang (sq f x).2) := rfl

/-- A vertex of a face is sent to the puncture. -/
theorem torusMap_vertex (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) {j : Fin 3} (hj : x.1 j = 1) :
    torusMap ⟨f, x⟩ = (1, 1) := by
  have h0 := x.2.1 0
  have h1 := x.2.1 1
  have h2 := x.2.1 2
  have hs := sum_three x
  rw [torusMap_apply]
  fin_cases f <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj ⊢ <;>
    simp only [sq_zero, sq_one] <;>
    first
    | (rw [show x.1 1 + x.1 2 = 0 by linarith, show x.1 2 = 0 by linarith, ang_zero])
    | (rw [show x.1 1 + x.1 2 = 1 by linarith, show x.1 2 = 0 by linarith, ang_zero, ang_one])
    | (rw [show x.1 1 + x.1 2 = 1 by linarith, hj, ang_one])
    | (rw [hj, show (1 : ℝ) - x.1 2 = 1 by linarith, ang_one])
    | (rw [show x.1 0 = 0 by linarith, show (1 : ℝ) - x.1 2 = 1 by linarith, ang_zero, ang_one])
    | (rw [show x.1 0 = 0 by linarith, hj, sub_self, ang_zero])

/-- Only the vertices of the faces are sent to the puncture. -/
theorem torusMap_ne (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) (hx : ∀ j, x.1 j ≠ 1) :
    torusMap ⟨f, x⟩ ≠ (1, 1) := by
  have h0 := x.2.1 0
  have h1 := x.2.1 1
  have h2 := x.2.1 2
  have hs := sum_three x
  rw [torusMap_apply]
  intro h
  obtain ⟨ha, hb⟩ := Prod.mk.inj h
  fin_cases f
  · simp only [Fin.zero_eta, sq_zero] at ha hb
    rw [ang_eq_one_iff ⟨by linarith, by linarith⟩] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hx 0 (by linarith)
    · exact hx 2 hb
    · exact hx 1 (by linarith)
    · exact hx 2 hb
  · simp only [Fin.mk_one, sq_one] at ha hb
    rw [ang_eq_one_iff ⟨by linarith, by linarith⟩] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hx 2 (by linarith)
    · exact hx 1 (by linarith)
    · exact hx 0 ha
    · exact hx 0 ha

theorem ang_eq_of {s s' : ℝ} (h : s = s' ∨ (s = 0 ∧ s' = 1) ∨ (s = 1 ∧ s' = 0)) :
    ang s = ang s' := by
  rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [ang_zero, ang_one]
  · rw [ang_zero, ang_one]

/-- The point `(a, b, c)` of the triangle. -/
def mk3 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) :
    stdSimplex ℝ (Fin 3) :=
  ⟨![a, b, c], fun j => by fin_cases j <;> simpa, by simpa [Fin.sum_univ_three] using h⟩

theorem ext3 {x y : stdSimplex ℝ (Fin 3)} (h0 : x.1 0 = y.1 0) (h1 : x.1 1 = y.1 1)
    (h2 : x.1 2 = y.1 2) : x = y :=
  Subtype.ext (funext fun j => by fin_cases j <;> assumption)

theorem mem_carrier {z : Torus} : z ∈ torusPunctured.carrier ↔ z ≠ (1, 1) := by
  simp [PuncturedSurface.carrier, torusPunctured]

/-- The faces minus their vertices inside the faces. -/
def incl : torusΔ.CutSurface → Σ _ : Fin 2, stdSimplex ℝ (Fin 3) :=
  Sigma.map id fun _ => Subtype.val

theorem isInducing_incl : IsInducing incl :=
  (isInducing_sigmaMap Function.injective_id).2 fun _ => IsInducing.subtypeVal

theorem mem_range_incl {k : Σ _ : Fin 2, stdSimplex ℝ (Fin 3)} (hk : torusMap k ≠ (1, 1)) :
    k ∈ range incl :=
  ⟨⟨k.1, k.2, fun _ hj => hk (torusMap_vertex k.1 k.2 hj)⟩, rfl⟩

/-- The gluing map of the two ideal triangles onto the once-punctured torus. -/
def realMap : C(torusΔ.CutSurface, torusPunctured.carrier) where
  toFun p := ⟨torusMap (incl p), mem_carrier.2 (torusMap_ne p.1 p.2.1 p.2.2)⟩
  continuous_toFun := (torusMap.continuous.comp
    (continuous_sigma_map.2 fun _ => continuous_subtype_val)).subtype_mk _

theorem isClosedMap_realMap : IsClosedMap realMap := by
  intro C hC
  have hCK : C = incl ⁻¹' closure (incl '' C) := by
    rw [← isInducing_incl.closure_eq_preimage_closure_image, hC.closure_eq]
  have e : realMap '' C = Subtype.val ⁻¹' (torusMap '' closure (incl '' C)) := by
    ext z
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨incl c, (Set.ext_iff.1 hCK c).1 hc, rfl⟩
    · rintro ⟨k, hk, hkz⟩
      obtain ⟨c, rfl⟩ := mem_range_incl (hkz ▸ mem_carrier.1 z.2)
      exact ⟨c, (Set.ext_iff.1 hCK c).2 hk, Subtype.ext hkz⟩
  rw [e]
  exact (isClosed_closure.isCompact.image torusMap.continuous).isClosed.preimage
    continuous_subtype_val

theorem realMap_surjective : Function.Surjective realMap := by
  rintro ⟨⟨a, b⟩, hz⟩
  rw [mem_carrier] at hz
  obtain ⟨s, hs, rfl⟩ := exists_ang a
  obtain ⟨t, ht, rfl⟩ := exists_ang b
  have hst : ¬ (s = 0 ∧ t = 0) := by
    rintro ⟨rfl, rfl⟩
    exact hz (by rw [ang_zero])
  rcases le_or_gt t s with h | h
  · refine ⟨⟨0, mk3 (1 - s) (s - t) t (by linarith [hs.2]) (by linarith) ht.1 (by ring), ?_⟩,
      ?_⟩
    · intro j
      fin_cases j <;> simp [mk3] <;> intro hj
      · exact hst ⟨by linarith, by linarith [ht.1]⟩
      · linarith [hs.2, ht.1]
      · linarith [ht.2]
    · refine Subtype.ext ?_
      change torusMap ⟨0, _⟩ = _
      rw [torusMap_apply, sq_zero]
      simp [mk3]
  · refine ⟨⟨1, mk3 s (t - s) (1 - t) hs.1 (by linarith) (by linarith [ht.2]) (by ring), ?_⟩,
      ?_⟩
    · intro j
      fin_cases j <;> simp [mk3] <;> intro hj
      · linarith [hs.2]
      · linarith [ht.2, hs.1]
      · linarith [hs.1]
    · refine Subtype.ext ?_
      change torusMap ⟨1, _⟩ = _
      rw [torusMap_apply, sq_one]
      simp [mk3]

theorem eq_of_torusMap_eq {f : Fin 2} {x y : stdSimplex ℝ (Fin 3)} (hx : ∀ j, x.1 j ≠ 1)
    (hy : ∀ j, y.1 j ≠ 1) (h : torusMap ⟨f, x⟩ = torusMap ⟨f, y⟩) : x = y := by
  have := x.2.1 0; have := x.2.1 1; have := x.2.1 2; have := sum_three x
  have := y.2.1 0; have := y.2.1 1; have := y.2.1 2; have := sum_three y
  rw [torusMap_apply, torusMap_apply] at h
  obtain ⟨ha, hb⟩ := Prod.mk.inj h
  fin_cases f
  · simp only [Fin.zero_eta, sq_zero] at ha hb
    rw [ang_eq_iff ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩] at ha hb
    rcases ha with ha | ⟨ha, -⟩ | ⟨-, ha⟩
    · rcases hb with hb | ⟨-, hb⟩ | ⟨hb, -⟩
      · exact ext3 (by linarith) (by linarith) hb
      · exact absurd hb (hy 2)
      · exact absurd hb (hx 2)
    · exact absurd (by linarith) (hx 0)
    · exact absurd (by linarith) (hy 0)
  · simp only [Fin.mk_one, sq_one] at ha hb
    rw [ang_eq_iff ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩] at ha hb
    rcases ha with ha | ⟨-, ha⟩ | ⟨ha, -⟩
    · rcases hb with hb | ⟨hb, -⟩ | ⟨-, hb⟩
      · exact ext3 ha (by linarith) (by linarith)
      · exact absurd (by linarith) (hx 2)
      · exact absurd (by linarith) (hy 2)
    · exact absurd ha (hy 0)
    · exact absurd ha (hx 0)

theorem glue_of_torusMap_eq {x y : stdSimplex ℝ (Fin 3)} (hx : ∀ j, x.1 j ≠ 1)
    (h : torusMap ⟨0, x⟩ = torusMap ⟨1, y⟩) :
    ∃ i t, x = triangleEdge i t ∧ y = triangleEdge i (σ t) := by
  have := x.2.1 0; have := x.2.1 1; have := x.2.1 2; have := sum_three x
  have := y.2.1 0; have := y.2.1 1; have := y.2.1 2; have := sum_three y
  rw [torusMap_apply, torusMap_apply, sq_zero, sq_one] at h
  obtain ⟨ha, hb⟩ := Prod.mk.inj h
  rw [ang_eq_iff ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩] at ha hb
  rcases ha with ha | ⟨ha, -⟩ | ⟨ha, ha'⟩
  · rcases hb with hb | ⟨hb, hb'⟩ | ⟨hb, -⟩
    · refine ⟨2, ⟨x.1 0, by linarith, by linarith⟩, ?_, ?_⟩ <;>
        refine ext3 ?_ ?_ ?_ <;> simp [triangleEdge] <;> linarith
    · refine ⟨0, ⟨x.1 1, by linarith, by linarith⟩, ?_, ?_⟩ <;>
        refine ext3 ?_ ?_ ?_ <;> simp [triangleEdge] <;> linarith
    · exact absurd hb (hx 2)
  · exact absurd (by linarith) (hx 0)
  · rcases hb with hb | ⟨hb, -⟩ | ⟨hb, -⟩
    · refine ⟨1, ⟨x.1 2, by linarith, by linarith⟩, ?_, ?_⟩ <;>
        refine ext3 ?_ ?_ ?_ <;> simp [triangleEdge] <;> linarith
    · exact absurd (by linarith) (hx 1)
    · exact absurd hb (hx 2)

/-- Glued sides have one image on the torus. -/
theorem torusMap_triangleEdge (i : Fin 3) (t : I) :
    torusMap ⟨0, triangleEdge i t⟩ = torusMap ⟨1, triangleEdge i (σ t)⟩ := by
  rw [torusMap_apply, torusMap_apply, sq_zero, sq_one, Prod.mk.injEq]
  refine ⟨ang_eq_of ?_, ang_eq_of ?_⟩ <;> fin_cases i <;> simp [triangleEdge]

/-- The once-punctured torus is glued from two ideal triangles along three edges. -/
def torusRealization : torusΔ.IdealRealization torusPunctured.carrier where
  toFun := realMap
  isQuotientMap := isClosedMap_realMap.isQuotientMap realMap.continuous realMap_surjective
  apply_eq_iff p q := by
    constructor
    · intro h
      have h' : torusMap (incl p) = torusMap (incl q) := congrArg Subtype.val h
      obtain ⟨f, x, hx⟩ := p
      obtain ⟨g, y, hy⟩ := q
      change torusMap ⟨f, x⟩ = torusMap ⟨g, y⟩ at h'
      fin_cases f <;> fin_cases g
      · obtain rfl := eq_of_torusMap_eq hx hy h'
        exact .refl _
      · obtain ⟨i, t, hxi, hyi⟩ := glue_of_torusMap_eq hx h'
        exact .rel _ _ ⟨0, 1, i, i, t, fun e => zero_ne_one (congrArg Prod.fst e), rfl,
          rfl, hxi, rfl, hyi⟩
      · obtain ⟨i, t, hyi, hxi⟩ := glue_of_torusMap_eq hy h'.symm
        exact .symm _ _ (.rel _ _ ⟨0, 1, i, i, t, fun e => zero_ne_one (congrArg Prod.fst e),
          rfl, rfl, hyi, rfl, hxi⟩)
      · obtain rfl := eq_of_torusMap_eq hx hy h'
        exact .refl _
    · intro h
      induction h with
      | rel a b hab =>
        obtain ⟨f, g, i, j, t, hne, hs, ha, hta, hb, htb⟩ := hab
        change i = j at hs
        subst hs
        obtain ⟨f', a⟩ := a
        obtain ⟨g', b⟩ := b
        obtain rfl : f' = f := ha
        obtain rfl : g' = g := hb
        refine Subtype.ext ?_
        change torusMap ⟨f', a.1⟩ = torusMap ⟨g', b.1⟩
        rw [hta, htb]
        fin_cases f' <;> fin_cases g'
        · exact absurd rfl hne
        · exact torusMap_triangleEdge i t
        · rw [← symm_symm t, symm_symm (σ t)]
          exact (torusMap_triangleEdge i (σ t)).symm
        · exact absurd rfl hne
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The ideal triangulation of the once-punctured torus by two triangles and three edges. -/
def torusIdealTriangulation : torusPunctured.IdealTriangulation := ⟨torusΔ, torusRealization⟩

end Torus

section Classical

open OreLocalization

/-- At `ℏ = 0`, `q = 1`. -/
theorem kashaevQ_zero : kashaevQ 0 = 1 := by simp [kashaevQ]

variable {X : Type}

/-- At `ℏ = 0` the generators commute. -/
theorem gen_commute (p p' : X × Fin 2) :
    Commute (KashaevSkewPolynomial.gen 0 p) (KashaevSkewPolynomial.gen 0 p') := by
  obtain ⟨t, i⟩ := p
  obtain ⟨t', j⟩ := p'
  show _ * _ = _ * _
  by_cases htt : t = t'
  · subst htt
    have key : KashaevSkewPolynomial.gen (X := X) 0 (t, 0) * KashaevSkewPolynomial.gen 0 (t, 1) =
        KashaevSkewPolynomial.gen 0 (t, 1) * KashaevSkewPolynomial.gen 0 (t, 0) := by
      have hr : kashaevRel X 0 (FreeAlgebra.ι ℂ (t, 0) * FreeAlgebra.ι ℂ (t, 1))
          (kashaevQ 0 ^ 2 • (FreeAlgebra.ι ℂ (t, 1) * FreeAlgebra.ι ℂ (t, 0))) :=
        Or.inl ⟨t, rfl, rfl⟩
      simp only [KashaevSkewPolynomial.gen, ← map_mul]
      rw [RingQuot.mkAlgHom_rel ℂ hr, kashaevQ_zero, one_pow, one_smul]
    fin_cases i <;> fin_cases j
    · rfl
    · exact key
    · exact key.symm
    · rfl
  · simp only [KashaevSkewPolynomial.gen, ← map_mul]
    exact RingQuot.mkAlgHom_rel ℂ (Or.inr ⟨t, t', i, j, htt, rfl, rfl⟩)

/-- At `ℏ = 0` the skew polynomial algebra is commutative. -/
theorem skewPolynomial_commute (a b : KashaevSkewPolynomial X 0) : Commute a b := by
  have hgen : ∀ p (b : KashaevSkewPolynomial X 0), Commute (KashaevSkewPolynomial.gen 0 p) b := by
    intro p b
    obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (kashaevRel X 0) b
    induction b using FreeAlgebra.induction with
    | grade0 c => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right c _
    | grade1 p' => exact gen_commute p p'
    | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
    | add a b ha hb => rw [map_add]; exact ha.add_right hb
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (kashaevRel X 0) a
  induction a using FreeAlgebra.induction with
  | grade0 c => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left c _
  | grade1 p => exact hgen p b
  | mul a a' ha ha' => rw [map_mul]; exact ha.mul_left ha'
  | add a a' ha ha' => rw [map_add]; exact ha.add_left ha'

/-- At `ℏ = 0` the non-zero-divisors are an Ore set (the algebra is commutative). -/
instance oreSet_zero (X : Type) : OreSet (nonZeroDivisors (KashaevSkewPolynomial X 0)) where
  ore_right_cancel r₁ r₂ s h :=
    ⟨s, by rw [(skewPolynomial_commute _ r₁).eq, (skewPolynomial_commute _ r₂).eq, h]⟩
  oreNum r _ := r
  oreDenom _ s := s
  ore_eq r s := (skewPolynomial_commute _ _).eq

/-- The commutative ring structure at `ℏ = 0`. -/
abbrev commRingZero : CommRing (KashaevSkewPolynomial X 0) :=
  { (inferInstance : Ring (KashaevSkewPolynomial X 0)) with
    mul_comm := fun a b => (skewPolynomial_commute a b).eq }

/-- `t̂ᵢ ↦ X_{t,i}`. -/
def toPoly : KashaevSkewPolynomial X 0 →ₐ[ℂ] MvPolynomial (X × Fin 2) ℂ :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ MvPolynomial.X, by
    rintro _ _ (⟨t, rfl, rfl⟩ | ⟨t, t', i, j, -, rfl, rfl⟩)
    · simp [kashaevQ_zero, mul_comm]
    · simp [mul_comm]⟩

/-- `X_{t,i} ↦ t̂ᵢ`. -/
def ofPoly : MvPolynomial (X × Fin 2) ℂ →ₐ[ℂ] KashaevSkewPolynomial X 0 :=
  letI := commRingZero (X := X)
  MvPolynomial.aeval (KashaevSkewPolynomial.gen 0)

theorem ofPoly_toPoly (a : KashaevSkewPolynomial X 0) : ofPoly (toPoly a) = a := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (kashaevRel X 0) a
  induction a using FreeAlgebra.induction with
  | grade0 c => simp only [AlgHom.commutes]
  | grade1 p => simp [toPoly, ofPoly, KashaevSkewPolynomial.gen]
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem toPoly_injective : Function.Injective (toPoly (X := X)) :=
  Function.LeftInverse.injective ofPoly_toPoly

instance : NoZeroDivisors (KashaevSkewPolynomial X 0) :=
  toPoly_injective.noZeroDivisors _ (map_zero _) (map_mul _)

instance : Nontrivial (KashaevSkewPolynomial X 0) :=
  ⟨⟨0, 1, fun h => zero_ne_one (α := MvPolynomial (X × Fin 2) ℂ)
    (by simpa using congrArg toPoly h)⟩⟩

/-- The Laurent polynomials `ℂ[t̂^{±1}]`. -/
abbrev Laurent (X : Type) : Type := AddMonoidAlgebra ℂ (X × Fin 2 →₀ ℤ)

example : IsDomain (Laurent X) := inferInstance

/-- The Laurent fraction field. -/
abbrev LaurentField (X : Type) : Type := FractionRing (Laurent X)

/-- `t̂ᵢ ↦` the Laurent monomial `t̂ᵢ`. -/
def toLaurent : KashaevSkewPolynomial X 0 →ₐ[ℂ] Laurent X :=
  (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ
    (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ))).comp toPoly

theorem toLaurent_injective : Function.Injective (toLaurent (X := X)) := by
  intro a b h
  apply toPoly_injective
  simp only [toLaurent, AlgHom.comp_apply, AddMonoidAlgebra.mapDomainAlgHom_apply] at h
  exact AddMonoidAlgebra.mapDomain_injective
    (Finsupp.mapRange_injective _ (by simp) Nat.cast_injective) h

theorem toLaurent_gen (p : X × Fin 2) :
    toLaurent (KashaevSkewPolynomial.gen 0 p) = AddMonoidAlgebra.single (Finsupp.single p 1) 1 := by
  simp [toLaurent, toPoly, KashaevSkewPolynomial.gen, MvPolynomial.X, MvPolynomial.monomial]

theorem gen_ne_zero (p : X × Fin 2) : KashaevSkewPolynomial.gen 0 p ≠ 0 := fun h => by
  have := congrArg toLaurent h
  rw [toLaurent_gen, map_zero] at this
  simp at this

/-- `A(X) → Frac ℂ[t̂^{±1}]` at `ℏ = 0`. -/
def toField : KashaevAlgebra X 0 →+* LaurentField X :=
  universalHom ((algebraMap (Laurent X) (LaurentField X)).comp (toLaurent (X := X)).toRingHom)
    { toFun s := Units.mk0 _ fun h => nonZeroDivisors.coe_ne_zero s <| toLaurent_injective <|
        (IsFractionRing.injective (Laurent X) (LaurentField X)) (h.trans (map_zero _).symm) |>.trans
          (map_zero _).symm
      map_one' := by ext; simp
      map_mul' := by intros; ext; simp } fun _ => rfl

theorem toField_num (r : KashaevSkewPolynomial X 0) :
    toField (numeratorRingHom r) = algebraMap (Laurent X) (LaurentField X) (toLaurent r) :=
  universalHom_commutes _ _ _

/-- `A(X)` is commutative at `ℏ = 0`. -/
theorem algebra_commute (a b : KashaevAlgebra X 0) : Commute a b := by
  let _ := commRingZero (X := X)
  exact Commute.all a b

/-- `t̂ᵢ` as a unit of `A(X)`. -/
def genUnit (p : X × Fin 2) : (KashaevAlgebra X 0)ˣ :=
  numeratorUnit ⟨_, mem_nonZeroDivisors_of_ne_zero (gen_ne_zero p)⟩

theorem coe_genUnit (p : X × Fin 2) :
    (genUnit p : KashaevAlgebra X 0) = KashaevAlgebra.gen 0 p := rfl

variable (t : X)

/-- The exponents of `t̂'₁ ↦ t̂₁⁻¹ t̂₂`, `t̂'₂ ↦ t̂₁⁻¹` (`A(τ_t · τ)` at `q = 1`). -/
def expChange : (X × Fin 2 →₀ ℤ) ≃+ (X × Fin 2 →₀ ℤ) where
  toFun v := v + Finsupp.single (t, 0) (-2 * v (t, 0) - v (t, 1)) +
    Finsupp.single (t, 1) (v (t, 0) - v (t, 1))
  invFun v := v + Finsupp.single (t, 0) (v (t, 1) - v (t, 0)) +
    Finsupp.single (t, 1) (-v (t, 0) - 2 * v (t, 1))
  left_inv v := by
    ext ⟨x, i⟩
    by_cases hx : x = t
    · subst hx; fin_cases i <;> simp <;> ring
    · simp [Ne.symm hx]
  right_inv v := by
    ext ⟨x, i⟩
    by_cases hx : x = t
    · subst hx; fin_cases i <;> simp <;> ring
    · simp [Ne.symm hx]
  map_add' v w := by
    ext ⟨x, i⟩
    by_cases hx : x = t
    · subst hx; fin_cases i <;> simp; ring
    · simp [Ne.symm hx]

open Classical in
/-- The values of `A(τ_t · τ)` at `q = 1`: `t̂'₁ ↦ t̂₁⁻¹ t̂₂`, `t̂'₂ ↦ t̂₁⁻¹`, others kept. -/
def decVal (p : X × Fin 2) : KashaevAlgebra X 0 :=
  if p.1 = t then
    (if p.2 = 0 then ↑(genUnit (t, 0))⁻¹ * KashaevAlgebra.gen 0 (t, 1) else ↑(genUnit (t, 0))⁻¹)
  else KashaevAlgebra.gen 0 p

/-- `A(τ_t · τ)` at `q = 1` on the skew polynomial algebra. -/
def decNum : KashaevSkewPolynomial X 0 →ₐ[ℂ] KashaevAlgebra X 0 :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ (decVal t), by
    rintro _ _ (⟨x, rfl, rfl⟩ | ⟨x, x', i, j, -, rfl, rfl⟩)
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, kashaevQ_zero, one_pow, one_smul]
      exact (algebra_commute _ _).eq
    · simp only [map_mul, FreeAlgebra.lift_ι_apply]
      exact (algebra_commute _ _).eq⟩

theorem decNum_gen (p : X × Fin 2) : decNum t (KashaevSkewPolynomial.gen 0 p) = decVal t p := by
  simp [decNum, KashaevSkewPolynomial.gen]

theorem single_neg_mul (v : X × Fin 2 →₀ ℤ) :
    (AddMonoidAlgebra.single (-v) (1 : ℂ) : Laurent X) * AddMonoidAlgebra.single v 1 = 1 := by
  rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul, AddMonoidAlgebra.one_def]

theorem toField_decNum (r : KashaevSkewPolynomial X 0) :
    toField (decNum t r) = algebraMap (Laurent X) (LaurentField X)
      (AddMonoidAlgebra.domCongr ℂ ℂ (expChange t) (toLaurent r)) := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (kashaevRel X 0) r
  induction a using FreeAlgebra.induction with
  | grade0 c =>
    simp only [AlgHom.commutes]
    rw [AlgEquiv.commutes]
    have h : algebraMap ℂ (KashaevAlgebra X 0) c = numeratorRingHom (algebraMap ℂ _ c) := rfl
    rw [h, toField_num, AlgHom.commutes]
  | grade1 p =>
    have hinv : (algebraMap (Laurent X) (LaurentField X)
        (AddMonoidAlgebra.single (Finsupp.single (t, 0) 1) 1))⁻¹ =
        algebraMap (Laurent X) (LaurentField X)
          (AddMonoidAlgebra.single (-Finsupp.single (t, 0) 1) 1) := by
      rw [inv_eq_of_mul_eq_one_left]
      rw [← map_mul, single_neg_mul, map_one]
    have hu : toField (↑(genUnit (t, 0))⁻¹ : KashaevAlgebra X 0) = algebraMap (Laurent X) _
        (AddMonoidAlgebra.single (-Finsupp.single (t, 0) 1) 1) := by
      rw [map_units_inv, coe_genUnit, KashaevAlgebra.gen, toField_num, toLaurent_gen, hinv]
    change toField (decNum t (KashaevSkewPolynomial.gen 0 p)) = algebraMap _ _
      (AddMonoidAlgebra.domCongr ℂ ℂ (expChange t) (toLaurent (KashaevSkewPolynomial.gen 0 p)))
    rw [decNum_gen, toLaurent_gen, AddMonoidAlgebra.domCongr_single]
    obtain ⟨x, i⟩ := p
    by_cases hx : x = t
    · subst hx
      have e0 : expChange x (Finsupp.single (x, 0) 1) =
          -Finsupp.single (x, 0) 1 + Finsupp.single (x, 1) 1 := by
        ext ⟨y, j⟩
        by_cases hy : y = x
        · subst hy; fin_cases j <;> simp [expChange]
        · simp [expChange, Ne.symm hy]
      have e1 : expChange x (Finsupp.single (x, 1) 1) = -Finsupp.single (x, 0) 1 := by
        ext ⟨y, j⟩
        by_cases hy : y = x
        · subst hy; fin_cases j <;> simp [expChange]
        · simp [expChange, Ne.symm hy]
      fin_cases i
      · show toField (decVal x (x, 0)) = _
        rw [decVal, if_pos rfl, if_pos rfl, map_mul, hu, KashaevAlgebra.gen, toField_num,
          toLaurent_gen, ← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]
        exact congrArg (fun v => algebraMap (Laurent X) (LaurentField X)
          (AddMonoidAlgebra.single v 1)) e0.symm
      · show toField (decVal x (x, 1)) = _
        rw [decVal, if_pos rfl, if_neg (show (1 : Fin 2) ≠ 0 by decide), hu]
        exact congrArg (fun v => algebraMap (Laurent X) (LaurentField X)
          (AddMonoidAlgebra.single v 1)) e1.symm
    · simp only [decVal, hx, if_false, KashaevAlgebra.gen, toField_num, toLaurent_gen]
      congr 2
      ext ⟨y, j⟩
      simp [expChange, Ne.symm hx]
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem decNum_ne_zero {r : KashaevSkewPolynomial X 0} (hr : r ≠ 0) : decNum t r ≠ 0 := by
  intro h
  have e := toField_decNum t r
  rw [h, map_zero] at e
  refine hr (toLaurent_injective ((AddMonoidAlgebra.domCongr ℂ ℂ (expChange t)).injective ?_))
  rw [map_zero, map_zero]
  exact IsFractionRing.injective (Laurent X) (LaurentField X) (e.symm.trans (map_zero _).symm)

/-- `s ↦ A(τ_t · τ)(s)` on the non-zero-divisors, as units. -/
def decUnits : nonZeroDivisors (KashaevSkewPolynomial X 0) →* (KashaevAlgebra X 0)ˣ where
  toFun s := Units.mk0 _ (decNum_ne_zero t (nonZeroDivisors.coe_ne_zero s))
  map_one' := Units.ext (by rw [Units.val_mk0, OneMemClass.coe_one, map_one, Units.val_one])
  map_mul' a b := Units.ext (by
    rw [Units.val_mk0, Units.val_mul, Units.val_mk0, Units.val_mk0, Submonoid.coe_mul, map_mul])

/-- `A(τ_t · τ)` at `q = 1`, as an algebra endomorphism of `A(X)`. -/
def decChange : KashaevAlgebra X 0 →ₐ[ℂ] KashaevAlgebra X 0 :=
  { universalHom (decNum t).toRingHom (decUnits t) fun _ => rfl with
    commutes' c := (universalHom_commutes (decNum t).toRingHom (decUnits t) (fun _ => rfl)).trans
      ((decNum t).commutes c) }

theorem decChange_gen (p : X × Fin 2) :
    decChange t (KashaevAlgebra.gen 0 p) = decVal t p :=
  (universalHom_commutes (decNum t).toRingHom (decUnits t) (fun _ => rfl)).trans (decNum_gen t p)

theorem decChange_other (x : X) (hx : x ≠ t) (i : Fin 2) :
    decChange t (KashaevAlgebra.gen 0 (x, i)) = KashaevAlgebra.gen 0 (x, i) := by
  rw [decChange_gen, decVal, if_neg hx]

theorem decChange_fst : KashaevAlgebra.gen 0 (t, 0) * decChange t (KashaevAlgebra.gen 0 (t, 0)) =
    kashaevQ 0 • KashaevAlgebra.gen 0 (t, 1) := by
  rw [decChange_gen, decVal, if_pos rfl, if_pos rfl, kashaevQ_zero, one_smul, ← coe_genUnit,
    ← mul_assoc, Units.mul_inv, one_mul]

theorem decChange_snd :
    KashaevAlgebra.gen 0 (t, 0) * decChange t (KashaevAlgebra.gen 0 (t, 1)) = 1 := by
  rw [decChange_gen, decVal, if_pos rfl, if_neg (show (1 : Fin 2) ≠ 0 by decide), ← coe_genUnit,
    Units.mul_inv]

end Classical

/-- The once-punctured torus, decorated at the corner `v₀` of both faces. -/
def torusDecorated : torusPunctured.DecoratedIdealTriangulation :=
  ⟨torusIdealTriangulation, fun _ => 0⟩

section Flip

open Set
open CombinatorialTriangulation (triangleEdge)

/-- The quarter turn `(a, b) ↦ (b, a⁻¹)` of the torus. -/
def rotTorus : Torus ≃ₜ Torus where
  toFun z := (z.2, z.1⁻¹)
  invFun z := (z.2⁻¹, z.1)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The quarter turn of the once-punctured torus. -/
def rot : torusPunctured.carrier ≃ₜ torusPunctured.carrier :=
  rotTorus.subtype fun z => by
    simp only [mem_carrier, Ne, rotTorus, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk,
      Prod.ext_iff, inv_eq_one]
    tauto

/-- The edges of the torus triangulation: `z₂ = 1`, `z₁ = 1`, `z₁ = z₂`. -/
def line : Fin 3 → Set Torus
  | 0 => {z | z.2 = 1}
  | 1 => {z | z.1 = 1}
  | 2 => {z | z.1 = z.2}

/-- The point `e_i(t)` of the side `i`, away from the vertices for `0 < t < 1`. -/
theorem triangleEdge_ne (i : Fin 3) (t : unitInterval) (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1) :
    ∀ j, (triangleEdge i t).1 j ≠ 1 := by
  intro j
  fin_cases i <;> fin_cases j <;> simp [triangleEdge] <;> first
    | linarith
    | (intro h; subst h; simp at h0 h1)

theorem torusMap_triangleEdge_mem (f : Fin 2) (i : Fin 3) (t : unitInterval) :
    torusMap ⟨f, triangleEdge i t⟩ ∈ line i := by
  rw [torusMap_apply]
  fin_cases f <;> fin_cases i <;> simp [line, sq, triangleEdge, ang_zero, ang_one]

theorem edge_eq (e : Fin 3) :
    torusIdealTriangulation.2.edge e = Subtype.val ⁻¹' line e := by
  ext z
  constructor
  · rintro ⟨⟨f, x, hx⟩, rfl, i, t, hi, hxt⟩
    change i = e at hi
    subst hi
    change torusMap ⟨f, x⟩ ∈ line i
    simp only at hxt
    subst hxt
    exact torusMap_triangleEdge_mem f i t
  · intro hz
    obtain ⟨⟨a, b⟩, hab⟩ := z
    have hne := mem_carrier.1 hab
    obtain ⟨s, hs, rfl⟩ := exists_ang a
    obtain ⟨u, hu, rfl⟩ := exists_ang b
    have key : ∀ (v : ℝ) (hv : v ∈ Ico (0 : ℝ) 1), ang v ≠ 1 → 0 < v := fun v hv h =>
      lt_of_le_of_ne hv.1 fun h' => h (by rw [← h', ang_zero])
    fin_cases e
    · change ang u = 1 at hz
      have hs0 : 0 < s := key s hs fun h => hne (by rw [h, hz])
      refine ⟨⟨(0 : Fin 2), triangleEdge 0 ⟨s, hs.1, hs.2.le⟩,
        triangleEdge_ne 0 ⟨s, hs.1, hs.2.le⟩ hs0 hs.2⟩, ?_, 0, ⟨s, hs.1, hs.2.le⟩, rfl, rfl⟩
      refine Subtype.ext ?_
      change (ang (sq 0 _).1, ang (sq 0 _).2) = (ang s, ang u)
      rw [hz]
      simp [incl, Sigma.map, sq, triangleEdge, ang_zero]
    · change ang s = 1 at hz
      have hu0 : 0 < u := key u hu fun h => hne (by rw [h, hz])
      refine ⟨⟨(0 : Fin 2), triangleEdge 1 ⟨u, hu.1, hu.2.le⟩,
        triangleEdge_ne 1 ⟨u, hu.1, hu.2.le⟩ hu0 hu.2⟩, ?_, 1, ⟨u, hu.1, hu.2.le⟩, rfl, rfl⟩
      refine Subtype.ext ?_
      change (ang (sq 0 _).1, ang (sq 0 _).2) = (ang s, ang u)
      rw [hz]
      simp [incl, Sigma.map, sq, triangleEdge, ang_one]
    · change ang s = ang u at hz
      have hs0 : 0 < s := key s hs fun h => hne (by rw [← hz, h])
      refine ⟨⟨(1 : Fin 2), triangleEdge 2 ⟨s, hs.1, hs.2.le⟩,
        triangleEdge_ne 2 ⟨s, hs.1, hs.2.le⟩ hs0 hs.2⟩, ?_, 2, ⟨s, hs.1, hs.2.le⟩, rfl, rfl⟩
      refine Subtype.ext ?_
      change (ang (sq 1 _).1, ang (sq 1 _).2) = (ang s, ang u)
      rw [← hz]
      simp [incl, Sigma.map, sq, triangleEdge]

/-- The once-punctured torus decorated for the flip of the diagonal: `x = 0` at `v₀`, `y = 1` at
`v₂`, so the diagonal (edge `2`) is `1^x = 2^y`. -/
def flipSource : torusPunctured.DecoratedIdealTriangulation :=
  ⟨torusIdealTriangulation, ![0, 2]⟩

/-- The flipped triangulation: the quarter turn of `flipSource`, whose diagonal is the
antidiagonal, decorated so that it is `0^{x'} = 1^{y'}`. -/
def flipTarget : torusPunctured.DecoratedIdealTriangulation :=
  ⟨(rot • flipSource).triangulation, ![1, 0]⟩

theorem flipTarget_edge (e : Fin 3) :
    flipTarget.triangulation.2.edge e = Subtype.val ⁻¹' (rotTorus.symm ⁻¹' line e) := by
  have h : flipTarget.triangulation.2.edge e = rot '' torusIdealTriangulation.2.edge e := by
    ext z
    constructor
    · rintro ⟨x, rfl, hx⟩
      exact ⟨_, ⟨x, rfl, hx⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl, hx⟩, rfl⟩
      exact ⟨x, rfl, hx⟩
  rw [h, edge_eq]
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    change rotTorus.symm (rotTorus w.1) ∈ line e
    rwa [Homeomorph.symm_apply_apply]
  · intro hz
    exact ⟨rot.symm z, hz, rot.apply_symm_apply z⟩

/-- Two faces that exhaust the faces of a decorated ideal triangulation of the punctured torus
cover it with their decorated triangles. -/
theorem range_decoratedFace_union (τ : torusPunctured.DecoratedIdealTriangulation)
    (a b : τ.triangulation.1.Face) (h : ∀ f, f = a ∨ f = b) :
    range (τ.decoratedFace a) ∪ range (τ.decoratedFace b) = univ := by
  refine eq_univ_of_forall fun z => ?_
  obtain ⟨⟨f, y⟩, rfl⟩ := τ.triangulation.2.isQuotientMap.surjective z
  have hz : τ.triangulation.2.toFun ⟨f, y⟩ ∈ range (τ.decoratedFace f) := by
    refine ⟨⟨⟨fun j => y.1.1 (j + τ.corner f), fun _ => y.1.2.1 _, ?_⟩, fun j => y.2 _⟩, ?_⟩
    · exact (Fintype.sum_equiv (Equiv.addRight _) _ _ fun _ => rfl).trans y.1.2.2
    · show τ.triangulation.2.toFun _ = τ.triangulation.2.toFun _
      refine congrArg τ.triangulation.2.toFun (Sigma.ext rfl (heq_of_eq ?_))
      exact Subtype.ext (Subtype.ext (funext fun j => by simp))
  rcases h f with rfl | rfl
  · exact Or.inl hz
  · exact Or.inr hz

/-- The inverse of `e^{2πib}` is `e^{2πi(1 - b)}`. -/
theorem ang_inv (b : ℝ) : (ang b)⁻¹ = ang (1 - b) := by
  simp only [ang]
  rw [mul_sub, mul_one, Circle.exp_sub, Circle.exp_two_pi, one_div]

theorem flip_isDecoratedFlip :
    flipSource.IsDecoratedFlip flipTarget (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) := by
  have eS := edge_eq
  have eT := flipTarget_edge
  refine ⟨(by decide : (0 : Fin 2) ≠ 1), (by decide : (0 : Fin 2) ≠ 1), rfl, rfl, ?_, ?_, ?_, ?_,
    ?_, ⟨Equiv.refl _, fun f => absurd f.2.2 ((by decide : ∀ f : Fin 2, f ≠ 0 → ¬ f ≠ 1) f.1
      f.2.1)⟩, ?_, ?_, ?_⟩
  · rintro (a : Fin 3) ha
    obtain ⟨q, hq, hsq⟩ : ∃ q : Circle, q ≠ 1 ∧ q * q ≠ 1 := by
      refine ⟨ang (1 / 4), ?_, ?_⟩
      · rw [Ne, ang_eq_one_iff (s := 1 / 4) ⟨by norm_num, by norm_num⟩]; norm_num
      · have e : ang (1 / 4) * ang (1 / 4) = ang (1 / 2) := by
          simp only [ang, ← Circle.exp_add]; congr 1; ring
        rw [e, Ne, ang_eq_one_iff (s := 1 / 2) ⟨by norm_num, by norm_num⟩]; norm_num
    have hp : (q, q⁻¹) ∈ torusPunctured.carrier :=
      mem_carrier.2 fun h => hq (congrArg Prod.fst h)
    have hm := congrArg (⟨_, hp⟩ ∈ ·) ha
    simp only [PuncturedSurface.DecoratedIdealTriangulation.arcSet] at hm
    change (_ ∈ torusIdealTriangulation.2.edge a) =
      (_ ∈ flipTarget.triangulation.2.edge (2 : Fin 3)) at hm
    rw [eS, eT] at hm
    fin_cases a <;> simp [line, rotTorus, hq] at hm
    exact hsq (mul_eq_one_iff_eq_inv.2 hm)
  · change flipTarget.triangulation.2.edge (0 : Fin 3) = torusIdealTriangulation.2.edge (1 : Fin 3)
    rw [eS, eT]; ext z; simp [line, rotTorus]
  · change flipTarget.triangulation.2.edge (1 : Fin 3) = torusIdealTriangulation.2.edge (0 : Fin 3)
    rw [eS, eT]; ext z; simp [line, rotTorus, inv_eq_one]
  · change flipTarget.triangulation.2.edge (1 : Fin 3) = torusIdealTriangulation.2.edge (0 : Fin 3)
    rw [eS, eT]; ext z; simp [line, rotTorus, inv_eq_one]
  · change flipTarget.triangulation.2.edge (0 : Fin 3) = torusIdealTriangulation.2.edge (1 : Fin 3)
    rw [eS, eT]; ext z; simp [line, rotTorus]
  · exact (range_decoratedFace_union _ _ _ (by decide : ∀ f : Fin 2, f = 0 ∨ f = 1)).trans
      (range_decoratedFace_union _ _ _ (by decide : ∀ f : Fin 2, f = 0 ∨ f = 1)).symm
  · intro ε hε
    refine ⟨min (ε / 2) (1 / 3), ⟨lt_min (by linarith) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num)⟩, fun p hp => ?_⟩
    have hδ1 := min_le_left (ε / 2) (1 / 3)
    have hδ2 := min_le_right (ε / 2) (1 / 3)
    have h1 := p.1.2.1 1
    have h2 := p.1.2.1 2
    have hs := sum_three p.1
    have hp0 := p.2 0
    refine ⟨⟨mk3 (1 - p.1.1 1 - 2 * p.1.1 2) (p.1.1 1 + p.1.1 2) (p.1.1 2) (by linarith)
      (by linarith) h2 (by ring), fun j => ?_⟩, ?_, ?_⟩
    · fin_cases j
      · show 1 - p.1.1 1 - 2 * p.1.1 2 ≠ 1
        exact fun h => hp0 (by linarith)
      · show p.1.1 1 + p.1.1 2 ≠ 1
        intro h
        linarith
      · show p.1.1 2 ≠ 1
        intro h
        linarith
    · show 1 - ε < 1 - p.1.1 1 - 2 * p.1.1 2
      linarith
    · apply Subtype.ext
      change ((ang (p.1.1 1 + p.1.1 2),
          (ang (1 - p.1.1 1 - 2 * p.1.1 2 + (p.1.1 1 + p.1.1 2)))⁻¹) : Torus) =
        (ang (p.1.1 1 + p.1.1 2), ang (p.1.1 2))
      rw [ang_inv]
      congr 2
      ring
  · intro ε hε
    refine ⟨min (ε / 2) (1 / 3), ⟨lt_min (by linarith) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num)⟩, fun q hq => ?_⟩
    have hδ1 := min_le_left (ε / 2) (1 / 3)
    have hδ2 := min_le_right (ε / 2) (1 / 3)
    have h1 := q.1.2.1 1
    have h2 := q.1.2.1 2
    have hs := sum_three q.1
    have hq0 := q.2 0
    refine ⟨⟨mk3 (q.1.1 2) (q.1.1 0 - q.1.1 2) (1 - q.1.1 0) h2 (by linarith) (by linarith)
      (by ring), fun j => ?_⟩, ?_, ?_⟩
    · fin_cases j
      · show q.1.1 2 ≠ 1
        intro h
        linarith
      · show q.1.1 0 - q.1.1 2 ≠ 1
        exact fun h => hq0 (by linarith)
      · show 1 - q.1.1 0 ≠ 1
        intro h
        linarith
    · show 1 - ε < q.1.1 0 - q.1.1 2
      linarith
    · apply Subtype.ext
      change ((ang (q.1.1 0 - q.1.1 2 + (1 - q.1.1 0)), ang (1 - q.1.1 0)) : Torus) =
        (ang (1 - q.1.1 2), (ang (q.1.1 0))⁻¹)
      rw [ang_inv]
      congr 2
      ring

end Flip

section Ptolemy

open OreLocalization

theorem toPoly_gen {X : Type} (p : X × Fin 2) :
    toPoly (KashaevSkewPolynomial.gen 0 p) = MvPolynomial.X p := by
  simp [toPoly, KashaevSkewPolynomial.gen]

/-- `ŝ = x̂₁ ŷ₂ + x̂₂` (`x = 0`, `y = 1`) in the skew polynomial algebra. -/
def sNum : KashaevSkewPolynomial (Fin 2) 0 :=
  KashaevSkewPolynomial.gen 0 (0, 0) * KashaevSkewPolynomial.gen 0 (1, 1) +
    KashaevSkewPolynomial.gen 0 (0, 1)

/-- `ŷ₁ + x̂₁ ŷ₂`, the image of `ŷ₁` under the inverse Ptolemy map. -/
def wNum : KashaevSkewPolynomial (Fin 2) 0 :=
  KashaevSkewPolynomial.gen 0 (1, 0) + KashaevSkewPolynomial.gen 0 (0, 0) *
    KashaevSkewPolynomial.gen 0 (1, 1)

theorem sNum_ne_zero : sNum ≠ 0 := fun h => by
  have := congrArg (fun r => MvPolynomial.eval (fun _ => (1 : ℂ)) (toPoly r)) h
  norm_num [sNum, toPoly_gen] at this

theorem wNum_ne_zero : wNum ≠ 0 := fun h => by
  have := congrArg (fun r => MvPolynomial.eval (fun _ => (1 : ℂ)) (toPoly r)) h
  norm_num [wNum, toPoly_gen] at this

/-- `ŝ` as a unit of `A(τ)`. -/
def sUnit : (KashaevAlgebra (Fin 2) 0)ˣ :=
  numeratorUnit ⟨sNum, mem_nonZeroDivisors_of_ne_zero sNum_ne_zero⟩

/-- `t̂ᵢ` in `A(Fin 2)`. -/
abbrev gA (p : Fin 2 × Fin 2) : KashaevAlgebra (Fin 2) 0 := KashaevAlgebra.gen 0 p

/-- `ŝ⁻¹` in `A(Fin 2)`. -/
abbrev sInv : KashaevAlgebra (Fin 2) 0 := ↑(sUnit⁻¹)

/-- The values of `A(τ^e · τ)` at `q = 1`: `x̂' ↦ (x̂₁ ŷ₁, ŝ)`, `ŷ' ↦ (ŷ₁ x̂₂ ŝ⁻¹, ŷ₂ ŝ⁻¹)`. -/
def ptolVal (p : Fin 2 × Fin 2) : KashaevAlgebra (Fin 2) 0 :=
  ![![gA (0, 0) * gA (1, 0), (sUnit : KashaevAlgebra (Fin 2) 0)],
    ![gA (1, 0) * gA (0, 1) * sInv, gA (1, 1) * sInv]] p.1 p.2

/-- `A(τ^e · τ)` at `q = 1` on the skew polynomial algebra. -/
def ptolNum : KashaevSkewPolynomial (Fin 2) 0 →ₐ[ℂ] KashaevAlgebra (Fin 2) 0 :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ ptolVal, by
    rintro _ _ (⟨x, rfl, rfl⟩ | ⟨x, x', i, j, -, rfl, rfl⟩)
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, kashaevQ_zero, one_pow, one_smul]
      exact (algebra_commute _ _).eq
    · simp only [map_mul, FreeAlgebra.lift_ι_apply]
      exact (algebra_commute _ _).eq⟩

theorem ptolNum_gen (p : Fin 2 × Fin 2) :
    ptolNum (KashaevSkewPolynomial.gen 0 p) = ptolVal p := by
  simp [ptolNum, KashaevSkewPolynomial.gen]

/-- `A(X) ⊃ ℂ[t̂] → Frac ℂ[t̂^{±1}]`. -/
def jField : KashaevSkewPolynomial (Fin 2) 0 →ₐ[ℂ] LaurentField (Fin 2) :=
  (IsScalarTower.toAlgHom ℂ (Laurent (Fin 2)) (LaurentField (Fin 2))).comp toLaurent

theorem jField_injective : Function.Injective jField :=
  (IsFractionRing.injective (Laurent (Fin 2)) (LaurentField (Fin 2))).comp toLaurent_injective

theorem toField_num' (r : KashaevSkewPolynomial (Fin 2) 0) :
    toField (numeratorRingHom r) = jField r := toField_num r

theorem jField_ne_zero {r : KashaevSkewPolynomial (Fin 2) 0} (hr : r ≠ 0) : jField r ≠ 0 :=
  fun h => hr (jField_injective (h.trans (map_zero _).symm))

/-- `t̂ᵢ` in the Laurent field. -/
abbrev g (p : Fin 2 × Fin 2) : LaurentField (Fin 2) := jField (KashaevSkewPolynomial.gen 0 p)

theorem toField_gen (p : Fin 2 × Fin 2) : toField (KashaevAlgebra.gen 0 p) = g p :=
  toField_num' _

theorem toField_sUnit : toField (sUnit : KashaevAlgebra (Fin 2) 0) = jField sNum :=
  toField_num' _

theorem toField_sUnit_inv :
    toField sInv = (jField sNum)⁻¹ := by
  rw [map_units_inv, toField_sUnit]

/-- The inverse Ptolemy map `ℂ[t̂] → Frac ℂ[t̂'^{±1}]`:
`x̂ ↦ (x̂'₁ / w, x̂'₂ - x̂'₁ ŷ'₂ x̂'₂ / w)`, `ŷ ↦ (w, ŷ'₂ x̂'₂)`, `w = ŷ'₁ + x̂'₁ ŷ'₂`. -/
def invVal (p : Fin 2 × Fin 2) : LaurentField (Fin 2) :=
  ![![g (0, 0) / jField wNum, g (0, 1) - g (0, 0) * g (1, 1) * g (0, 1) / jField wNum],
    ![jField wNum, g (1, 1) * g (0, 1)]] p.1 p.2

/-- The inverse Ptolemy map on the skew polynomial algebra. -/
def invNum : KashaevSkewPolynomial (Fin 2) 0 →ₐ[ℂ] LaurentField (Fin 2) :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ invVal, by
    rintro _ _ (⟨x, rfl, rfl⟩ | ⟨x, x', i, j, -, rfl, rfl⟩)
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, kashaevQ_zero, one_pow, one_smul]
      exact mul_comm _ _
    · simp only [map_mul, FreeAlgebra.lift_ι_apply]
      exact mul_comm _ _⟩

theorem invNum_gen (p : Fin 2 × Fin 2) :
    invNum (KashaevSkewPolynomial.gen 0 p) = invVal p := by
  simp [invNum, KashaevSkewPolynomial.gen]

theorem jField_wNum : jField wNum = g (1, 0) + g (0, 0) * g (1, 1) := by
  simp [wNum]

theorem jField_sNum : jField sNum = g (0, 0) * g (1, 1) + g (0, 1) := by
  simp [sNum]

theorem invNum_sNum : invNum sNum = g (0, 1) := by
  have hw := jField_ne_zero wNum_ne_zero
  simp only [sNum, map_add, map_mul, invNum_gen]
  simp only [invVal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp
  ring

/-- On `t̂ᵢ`: the Ptolemy map followed by its inverse is the identity, up to a power of `x̂'₂`. -/
abbrev PtolInv (p : Fin 2 × Fin 2) : Prop :=
  ∃ (N : ℕ) (a : KashaevSkewPolynomial (Fin 2) 0),
    jField a = toField (ptolVal p) * jField sNum ^ N ∧ invNum a = g p * g (0, 1) ^ N

theorem ptolInv_00 : PtolInv (0, 0) := by
  have hw := jField_ne_zero wNum_ne_zero
  refine ⟨0, KashaevSkewPolynomial.gen 0 (0, 0) * KashaevSkewPolynomial.gen 0 (1, 0), ?_, ?_⟩
  · simp [ptolVal, toField_gen]
  · simp only [map_mul, invNum_gen, invVal, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, pow_zero, mul_one]
    field_simp

theorem ptolInv_01 : PtolInv (0, 1) := by
  refine ⟨0, sNum, ?_, ?_⟩
  · simp [ptolVal, toField_sUnit]
  · rw [invNum_sNum, pow_zero, mul_one]

theorem ptolInv_10 : PtolInv (1, 0) := by
  have hw := jField_ne_zero wNum_ne_zero
  have hs := jField_ne_zero sNum_ne_zero
  refine ⟨1, KashaevSkewPolynomial.gen 0 (1, 0) * KashaevSkewPolynomial.gen 0 (0, 1), ?_, ?_⟩
  · simp only [ptolVal, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_mul, toField_gen, toField_sUnit_inv, pow_one]
    field_simp
  · simp only [map_mul, invNum_gen, invVal, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, pow_one]
    rw [jField_wNum] at hw ⊢
    field_simp
    ring

theorem ptolInv_11 : PtolInv (1, 1) := by
  have hs := jField_ne_zero sNum_ne_zero
  refine ⟨1, KashaevSkewPolynomial.gen 0 (1, 1), ?_, ?_⟩
  · simp only [ptolVal, Matrix.cons_val_one, Matrix.cons_val_fin_one, toField_gen,
      map_mul, toField_sUnit_inv, pow_one]
    field_simp
  · simp only [invNum_gen, invVal, Matrix.cons_val_one, Matrix.cons_val_fin_one, pow_one]

/-- The Ptolemy map followed by its inverse is the identity, up to a power of `x̂'₂`. -/
theorem ptol_left_inv (r : KashaevSkewPolynomial (Fin 2) 0) : ∃ (N : ℕ) (a : _),
    jField a = toField (ptolNum r) * jField sNum ^ N ∧ invNum a = jField r * g (0, 1) ^ N := by
  have hw := jField_ne_zero wNum_ne_zero
  have hs := jField_ne_zero sNum_ne_zero
  obtain ⟨r, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (kashaevRel (Fin 2) 0) r
  induction r using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes]
    refine ⟨0, algebraMap ℂ _ c, ?_, ?_⟩
    · rw [pow_zero, mul_one, AlgHom.commutes, AlgHom.commutes]
      exact ((toField_num' _).trans (jField.commutes c)).symm
    · rw [pow_zero, mul_one, AlgHom.commutes, AlgHom.commutes]
  | grade1 p =>
    change ∃ (N : ℕ) (a : _), jField a = toField (ptolNum (KashaevSkewPolynomial.gen 0 p)) *
      jField sNum ^ N ∧ invNum a = jField (KashaevSkewPolynomial.gen 0 p) * g (0, 1) ^ N
    rw [ptolNum_gen]
    obtain ⟨i, j⟩ := p
    fin_cases i <;> fin_cases j
    exacts [ptolInv_00, ptolInv_01, ptolInv_10, ptolInv_11]
  | mul a b ha hb =>
    obtain ⟨N, a', ha1, ha2⟩ := ha
    obtain ⟨M, b', hb1, hb2⟩ := hb
    refine ⟨N + M, a' * b', ?_, ?_⟩
    · rw [map_mul, ha1, hb1, map_mul, map_mul, map_mul]; ring
    · rw [map_mul, ha2, hb2, map_mul, map_mul]; ring
  | add a b ha hb =>
    obtain ⟨N, a', ha1, ha2⟩ := ha
    obtain ⟨M, b', hb1, hb2⟩ := hb
    refine ⟨N + M, a' * sNum ^ M + b' * sNum ^ N, ?_, ?_⟩
    · simp only [map_add, map_mul, map_pow, ha1, hb1]; ring
    · simp only [map_add, map_mul, map_pow, ha2, hb2, invNum_sNum]; ring

theorem ptolNum_ne_zero {r : KashaevSkewPolynomial (Fin 2) 0} (hr : r ≠ 0) : ptolNum r ≠ 0 := by
  intro h
  obtain ⟨N, a, h1, h2⟩ := ptol_left_inv r
  rw [h, map_zero, zero_mul] at h1
  have ha : a = 0 := jField_injective (h1.trans (map_zero _).symm)
  rw [ha, map_zero] at h2
  have hg : g (0, 1) ^ N ≠ 0 := pow_ne_zero _ (jField_ne_zero (gen_ne_zero _))
  exact jField_ne_zero hr ((mul_eq_zero.1 h2.symm).resolve_right hg)

/-- `s ↦ A(τ^e · τ)(s)` on the non-zero-divisors, as units. -/
def ptolUnits : nonZeroDivisors (KashaevSkewPolynomial (Fin 2) 0) →* (KashaevAlgebra (Fin 2) 0)ˣ
    where
  toFun s := Units.mk0 _ (ptolNum_ne_zero (nonZeroDivisors.coe_ne_zero s))
  map_one' := Units.ext (by rw [Units.val_mk0, OneMemClass.coe_one, map_one, Units.val_one])
  map_mul' a b := Units.ext (by
    rw [Units.val_mk0, Units.val_mul, Units.val_mk0, Units.val_mk0, Submonoid.coe_mul, map_mul])

/-- `A(τ^e · τ)` at `q = 1`, as an algebra endomorphism of `A(Fin 2)`. -/
def ptolAlg : KashaevAlgebra (Fin 2) 0 →ₐ[ℂ] KashaevAlgebra (Fin 2) 0 :=
  { universalHom ptolNum.toRingHom ptolUnits fun _ => rfl with
    commutes' c := (universalHom_commutes ptolNum.toRingHom ptolUnits (fun _ => rfl)).trans
      (ptolNum.commutes c) }

theorem ptolAlg_gen (p : Fin 2 × Fin 2) :
    ptolAlg (KashaevAlgebra.gen 0 p) = ptolVal p :=
  (universalHom_commutes ptolNum.toRingHom ptolUnits (fun _ => rfl)).trans (ptolNum_gen p)

/-- Degenerate (`ℏ = 0`, `q = 1`): `A(τ^e · τ)` for the flip of the diagonal of the decorated
once-punctured torus, `x̂' ↦ (x̂₁ ŷ₁, ŝ)`, `ŷ' ↦ (ŷ₁ x̂₂ ŝ⁻¹, ŷ₂ ŝ⁻¹)`, `ŝ = x̂₁ ŷ₂ + x̂₂`.
Catalogue: qt-con-the-morphism-a-tau-e-tau-quantized-ptolemy-pentagon-transfor. -/
def ptolTorus : flipSource.ElementaryMoveMorphism 0 flip_isDecoratedFlip where
  toAlgHom := ptolAlg
  map_other f := absurd f.2.2 ((by decide : ∀ f : Fin 2, f ≠ 0 → ¬ f ≠ 1) f.1 f.2.1)
  map_x'_fst := ptolAlg_gen (0, 0)
  map_x'_snd := by
    refine (ptolAlg_gen (0, 1)).trans ?_
    change numeratorRingHom sNum = gA (0, 0) * gA (1, 1) + gA (0, 1)
    rw [sNum, map_add, map_mul]
    rfl
  map_y'_fst := by
    refine (congrArg₂ (· * ·) (ptolAlg_gen (1, 0)) (ptolAlg_gen (0, 1))).trans ?_
    change gA (1, 0) * gA (0, 1) * sInv * ↑sUnit = _
    rw [mul_assoc _ sInv, Units.inv_mul, mul_one]
    rfl
  map_y'_snd := by
    refine (congrArg₂ (· * ·) (ptolAlg_gen (1, 1)) (ptolAlg_gen (0, 1))).trans ?_
    change gA (1, 1) * sInv * ↑sUnit = _
    rw [mul_assoc, Units.inv_mul, mul_one]
    rfl

end Ptolemy

section NoTriangulation

open Set Topology CombinatorialTriangulation
open scoped Manifold

/-- `x₀x₁ + x₁x₂ + x₂x₀`. -/
def pairSum (x : Fin 3 → ℝ) : ℝ := x 0 * x 1 + x 1 * x 2 + x 2 * x 0

theorem continuous_pairSum : Continuous pairSum := by unfold pairSum; fun_prop

/-- On the point `e_i(t)` of a side, `pairSum` is `(1 - t) t`. -/
theorem pairSum_triangleEdge (i : Fin 3) (t : unitInterval) :
    pairSum (triangleEdge i t).1 = (1 - (t : ℝ)) * t := by
  fin_cases i <;> simp [pairSum, triangleEdge]

/-- `pairSum` is positive off the vertices. -/
theorem pairSum_pos (x : stdSimplex ℝ (Fin 3)) (hx : ∀ j, x.1 j ≠ 1) : 0 < pairSum x.1 := by
  have h0 := x.2.1 0; have h1 := x.2.1 1; have h2 := x.2.1 2
  have hs := sum_three x
  have a0 := hx 0; have a1 := hx 1; have a2 := hx 2
  unfold pairSum
  by_contra hneg
  have q0 := mul_nonneg h0 h1; have q1 := mul_nonneg h1 h2; have q2 := mul_nonneg h2 h0
  have p0 : x.1 0 * x.1 1 = 0 := by linarith
  have p1 : x.1 1 * x.1 2 = 0 := by linarith
  have p2 : x.1 2 * x.1 0 = 0 := by linarith
  rcases mul_eq_zero.1 p0 with e | e
  · rcases mul_eq_zero.1 p1 with e' | e'
    · exact a2 (by linarith)
    · exact a1 (by linarith)
  · rcases mul_eq_zero.1 p2 with e' | e'
    · exact a0 (by linarith)
    · exact a2 (by linarith)

/-- Glued points have one value of `pairSum`. -/
theorem pairSum_eq_of_apply_eq {Δ : CombinatorialTriangulation} {X : Type*} [TopologicalSpace X]
    (T : Δ.IdealRealization X) {x y : Δ.CutSurface} (h : T.toFun x = T.toFun y) :
    pairSum x.2.1.1 = pairSum y.2.1.1 := by
  have e := (T.apply_eq_iff x y).1 h
  clear h
  induction e with
  | rel a b hab =>
    obtain ⟨f, g, i, j, t, -, -, -, ha, -, hb⟩ := hab
    rw [ha, hb, pairSum_triangleEdge, pairSum_triangleEdge, unitInterval.coe_symm_eq]
    ring
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The ideal triangle is convex, hence preconnected. -/
theorem preconnectedSpace_face :
    PreconnectedSpace {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} := by
  have hc : Convex ℝ {x : Fin 3 → ℝ | x ∈ stdSimplex ℝ (Fin 3) ∧ ∀ j, x j ≠ 1} := by
    intro a ha b hb s u hs hu hsu
    refine ⟨convex_stdSimplex ℝ (Fin 3) ha.1 hb.1 hs hu hsu, fun j h => ?_⟩
    have ha' : a j < 1 := lt_of_le_of_ne (mem_Icc_of_mem_stdSimplex ha.1 j).2 (ha.2 j)
    have hb' : b j < 1 := lt_of_le_of_ne (mem_Icc_of_mem_stdSimplex hb.1 j).2 (hb.2 j)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    rcases hs.lt_or_eq with hs0 | hs0
    · have := mul_lt_mul_of_pos_left ha' hs0
      nlinarith
    · subst hs0
      have hu1 : u = 1 := by linarith
      subst hu1
      linarith
  have := Subtype.preconnectedSpace hc.isPreconnected
  let e : {x : Fin 3 → ℝ | x ∈ stdSimplex ℝ (Fin 3) ∧ ∀ j, x j ≠ 1} →
      {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  have he : Continuous e := (continuous_subtype_val.subtype_mk _).subtype_mk _
  have hs : Function.Surjective e := fun y => ⟨⟨y.1.1, y.1.2, y.2⟩, rfl⟩
  refine ⟨?_⟩
  rw [← image_univ_of_surjective hs]
  exact isPreconnected_univ.image e he.continuousOn

/-- A space with a nonempty compact clopen subset has no ideal realization: `pairSum` descends to
it, positive, with a positive minimum on the piece, which contains a whole face and so points
near a vertex. -/
theorem not_idealRealization {Δ : CombinatorialTriangulation} {X : Type*} [TopologicalSpace X]
    (T : Δ.IdealRealization X) {K : Set X} (hK : IsCompact K) (hc : IsClopen K)
    (hne : K.Nonempty) : False := by
  have hsurj := T.isQuotientMap.surjective
  let g : X → ℝ := fun z => pairSum (Function.surjInv hsurj z).2.1.1
  have hg : ∀ x, g (T.toFun x) = pairSum x.2.1.1 := fun x =>
    pairSum_eq_of_apply_eq T (Function.surjInv_eq hsurj _)
  have hgc : Continuous g := by
    rw [T.isQuotientMap.continuous_iff]
    have : g ∘ T.toFun = fun x => pairSum x.2.1.1 := funext hg
    rw [this]
    exact continuous_sigma fun _ =>
      continuous_pairSum.comp (continuous_subtype_val.comp continuous_subtype_val)
  obtain ⟨z₀, hz₀K, hmin⟩ := hK.exists_isMinOn hne hgc.continuousOn
  obtain ⟨x₀, hx₀⟩ := hsurj z₀
  have hμ : 0 < g z₀ := by rw [← hx₀, hg]; exact pairSum_pos _ x₀.2.2
  obtain ⟨⟨f, q⟩, hq⟩ := hsurj z₀
  have hface : ∀ r, T.toFun ⟨f, r⟩ ∈ K := by
    have hcl : IsClopen {r | T.toFun ⟨f, r⟩ ∈ K} :=
      hc.preimage (T.toFun.continuous.comp continuous_sigmaMk)
    have := preconnectedSpace_face
    have := hcl.eq_univ ⟨q, show T.toFun ⟨f, q⟩ ∈ K by rw [hq]; exact hz₀K⟩
    exact fun r => (eq_univ_iff_forall.1 this) r
  set ε := min (g z₀) (1 / 2) with hε
  have hε0 : 0 < ε := lt_min hμ (by norm_num)
  have hε1 : ε ≤ 1 / 2 := min_le_right _ _
  have hεμ : ε ≤ g z₀ := min_le_left _ _
  let r : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} :=
    ⟨mk3 (1 - ε) ε 0 (by linarith) hε0.le le_rfl (by ring), fun j => by
      fin_cases j <;> simp [mk3] <;> intro h <;> linarith⟩
  have h1 := isMinOn_iff.1 hmin _ (hface r)
  rw [hg] at h1
  have h2 : pairSum r.1.1 = (1 - ε) * ε := by simp [r, mk3, pairSum]
  rw [h2] at h1
  nlinarith [mul_pos hε0 hε0]

/-- Two disjoint tori, the first punctured once: the second is a compact component of `S` with no
puncture. -/
def twoTori : PuncturedSurface ((𝓡 1).prod (𝓡 1)) (Torus ⊕ Torus) where
  punctures := {Sum.inl (1, 1)}
  meets_boundary x hx := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  finrank_eq := by simp [Module.finrank_prod]
  compactSpace := inferInstance
  t2Space := inferInstance

/-- The points of the second torus are not punctures. -/
theorem inr_mem_carrier (z : Torus) : (Sum.inr z : Torus ⊕ Torus) ∈ twoTori.carrier := by
  simp [PuncturedSurface.carrier, twoTori]

/-- The unpunctured torus inside `S`. -/
def secondTorus : C(Torus, twoTori.carrier) :=
  ⟨fun z => ⟨Sum.inr z, inr_mem_carrier z⟩, continuous_inr.subtype_mk inr_mem_carrier⟩

/-- The two tori, one punctured, have no decorated ideal triangulation. -/
theorem twoTori_not_decorated (τ : twoTori.DecoratedIdealTriangulation) : False := by
  have hK : IsCompact (range secondTorus) := isCompact_range secondTorus.continuous
  have hr : range secondTorus = Subtype.val ⁻¹' range (Sum.inr : Torus → Torus ⊕ Torus) := by
    ext ⟨z, hz⟩
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w, by simpa [secondTorus] using congrArg Subtype.val hw⟩
    · rintro ⟨w, hw⟩
      exact ⟨w, Subtype.ext (by simpa [secondTorus] using hw)⟩
  have hc : IsClopen (range secondTorus) := by
    rw [hr]; exact isClopen_range_inr.preimage continuous_subtype_val
  exact not_idealRealization τ.triangulation.2 hK hc (range_nonempty _)

instance : IsEmpty twoTori.DecoratedIdealTriangulation := ⟨twoTori_not_decorated⟩

end NoTriangulation

section Orientation

open Set unitInterval Real Topology

/-- `Circle.exp : ℝ → S¹` is a covering map. -/
theorem isCoveringMap_circleExp : IsCoveringMap Circle.exp := by
  have := (AddCircle.isCoveringMap_coe (2 * π)).homeomorph_comp AddCircle.homeomorphCircle'
  convert this using 1
  funext x
  exact (AddCircle.homeomorphCircle'_apply_mk x).symm

/-- A continuous function on a preconnected space with values in `2πℤ` is constant. -/
theorem eq_of_forall_mem_zmul {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f : X → ℝ} (hf : Continuous f) (h : ∀ x, ∃ m : ℤ, f x = m * (2 * π)) (a b : X) :
    f a = f b := by
  have key : ∀ a b : X, ∀ m₀ m₁ : ℤ, f a = m₀ * (2 * π) → f b = m₁ * (2 * π) → ¬m₀ < m₁ := by
    intro a b m₀ m₁ ha hb hlt
    have hπ := pi_pos
    have hm : (m₀ : ℝ) + 1 ≤ m₁ := by exact_mod_cast hlt
    obtain ⟨t, ht⟩ := intermediate_value_univ a b hf
      (show ((m₀ : ℝ) + 1 / 2) * (2 * π) ∈ Icc (f a) (f b) from
        ⟨by rw [ha]; nlinarith, by rw [hb]; nlinarith⟩)
    obtain ⟨m, hm'⟩ := h t
    have h2 : ((m₀ : ℝ) + 1 / 2) = m :=
      mul_right_cancel₀ (by positivity : (2 * π) ≠ 0) (ht.symm.trans hm')
    have h3 : (2 * m₀ + 1 : ℤ) = 2 * m := by
      have : (2 * m₀ + 1 : ℝ) = 2 * m := by linarith
      exact_mod_cast this
    omega
  obtain ⟨m₀, h₀⟩ := h a
  obtain ⟨m₁, h₁⟩ := h b
  rcases lt_trichotomy m₀ m₁ with hlt | rfl | hlt
  · exact (key a b m₀ m₁ h₀ h₁ hlt).elim
  · rw [h₀, h₁]
  · exact (key b a m₁ m₀ h₁ h₀ hlt).elim

/-- Two points of the circle which scale the same nonzero `z` to itself are equal. -/
theorem circle_eq_of_mul_norm {a b : Circle} {z : ℂ} (hz : z ≠ 0) (ha : (a : ℂ) * ‖z‖ = z)
    (hb : (b : ℂ) * ‖z‖ = z) : a = b :=
  Circle.ext (mul_right_cancel₀ (by exact_mod_cast norm_ne_zero_iff.2 hz) (ha.trans hb.symm))

/-- Lifts along `Circle.exp` of the same point differ by a multiple of `2π`. -/
theorem exists_sub_eq_zmul {a b : ℝ} (h : Circle.exp a = Circle.exp b) :
    ∃ m : ℤ, a - b = m * (2 * π) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  exact ⟨m, by rw [hm]; ring⟩

/-- The direction `z / ‖z‖` of a nowhere-zero continuous map to `ℂ`. -/
def normC {Y : Type*} [TopologicalSpace Y] (F : C(Y, ℂ)) (hF : ∀ y, F y ≠ 0) : C(Y, Circle) where
  toFun y := ⟨F y / ‖F y‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hF y))])⟩
  continuous_toFun := continuous_induced_rng.2 <|
    F.continuous.div (Complex.continuous_ofReal.comp F.continuous.norm) fun y => by
      exact_mod_cast norm_ne_zero_iff.2 (hF y)

theorem normC_mul {Y : Type*} [TopologicalSpace Y] (F : C(Y, ℂ)) (hF : ∀ y, F y ≠ 0) (y : Y) :
    (normC F hF y : ℂ) * ‖F y‖ = F y :=
  div_mul_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.2 (hF y))

/-- The midpoint of `I`. -/
def halfI : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The angle `2πt + π/4`. -/
def circAngle (t : ℝ) : ℝ := 2 * π * t + π / 4

/-- The circle of radius `1/4` around the centre of the square, starting at angle `π/4`. -/
def circPt (t : I) : I × I :=
  (⟨1 / 2 + cos (circAngle t) / 4, by
      constructor <;> linarith [neg_one_le_cos (circAngle t), cos_le_one (circAngle t)]⟩,
    ⟨1 / 2 + sin (circAngle t) / 4, by
      constructor <;> linarith [neg_one_le_sin (circAngle t), sin_le_one (circAngle t)]⟩)

/-- The centre of the square. -/
def sqCenter : I × I := (halfI, halfI)

theorem continuous_circPt : Continuous circPt := by
  unfold circPt circAngle
  fun_prop

theorem circPt_ne_center (t : I) : circPt t ≠ sqCenter := by
  intro h
  have h1 := congrArg (fun p : I × I => (p.1 : ℝ)) h
  have h2 := congrArg (fun p : I × I => (p.2 : ℝ)) h
  simp only [circPt, sqCenter, halfI] at h1 h2
  have hc : cos (circAngle t) = 0 := by linarith
  have hs : sin (circAngle t) = 0 := by linarith
  have := sin_sq_add_cos_sq (circAngle t)
  rw [hc, hs] at this
  norm_num at this

theorem circPt_one : circPt 1 = circPt 0 := by
  have h : circAngle ((1 : I) : ℝ) = circAngle ((0 : I) : ℝ) + 2 * π := by
    simp only [circAngle, Icc.coe_one, Icc.coe_zero]; ring
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp only [circPt, h, cos_add_two_pi]
  · simp only [circPt, h, sin_add_two_pi]

theorem circPt_symm (t : I) : circPt (σ t) = (circPt t).swap := by
  have h : circAngle ((σ t : I) : ℝ) = (π / 2 - circAngle t) + 2 * π := by
    simp only [circAngle, coe_symm_eq]; ring
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp only [circPt, Prod.swap, h, cos_add_two_pi, cos_pi_div_two_sub]
  · simp only [circPt, Prod.swap, h, sin_add_two_pi, sin_pi_div_two_sub]

/-- The direction `F(c_t) - F(c)` of `F : I × I → ℂ` along the small circle around the centre. -/
def windDir (F : I × I → ℂ) (t : I) : ℂ := F (circPt t) - F sqCenter

/-- `F` winds positively: its direction along the small circle has an increasing lift. -/
def WindsPos (F : I × I → ℂ) : Prop :=
  ∃ G : C(I, ℝ), (∀ t, (Circle.exp (G t) : ℂ) * ‖windDir F t‖ = windDir F t) ∧ G 0 < G 1

theorem windDir_ne_zero {F : I × I → ℂ} (hF : Function.Injective F) (t : I) : windDir F t ≠ 0 :=
  sub_ne_zero.2 fun h => circPt_ne_center t (hF h)

theorem windsPos_add_const (F : I × I → ℂ) (k : ℂ) : WindsPos (fun p => F p + k) ↔ WindsPos F := by
  have : windDir (fun p => F p + k) = windDir F := funext fun t => add_sub_add_right_eq_sub _ _ _
  rw [WindsPos, WindsPos, this]

/-- Positive winding is preserved along isotopies through injective maps. -/
theorem windsPos_isotopy (H : C(I × (I × I), ℂ)) (hH : ∀ t, Function.Injective (H.curry t))
    (h0 : WindsPos (H.curry 0)) : WindsPos (H.curry 1) := by
  obtain ⟨G, hG, hlt⟩ := h0
  let F : C(I × I, ℂ) :=
    ⟨fun x => H (x.1, circPt x.2) - H (x.1, sqCenter),
      (H.continuous.comp (continuous_fst.prodMk (continuous_circPt.comp continuous_snd))).sub
        (H.continuous.comp (continuous_fst.prodMk continuous_const))⟩
  have hF : ∀ x, F x ≠ 0 := fun x => windDir_ne_zero (F := H.curry x.1) (hH x.1) x.2
  let K := normC F hF
  have H_0 : ∀ a, K (0, a) = Circle.exp (G a) := fun a =>
    circle_eq_of_mul_norm (hF (0, a)) (normC_mul F hF (0, a)) (hG a)
  let L := isCoveringMap_circleExp.liftHomotopy K G H_0
  have hL : ∀ x, Circle.exp (L x) = K x := fun x =>
    congr_fun (isCoveringMap_circleExp.liftHomotopy_lifts K G H_0) x
  have hF1 : ∀ s : I, F (s, 1) = F (s, 0) := fun s => by
    show H (s, circPt 1) - _ = H (s, circPt 0) - _
    rw [circPt_one]
  have hK : ∀ s : I, K (s, 1) = K (s, 0) := fun s => Circle.ext (by
    show F (s, 1) / (‖F (s, 1)‖ : ℂ) = F (s, 0) / ‖F (s, 0)‖
    rw [hF1])
  let d : I → ℝ := fun s => L (s, 1) - L (s, 0)
  have hd : d 0 = d 1 := eq_of_forall_mem_zmul (f := d)
    ((L.continuous.comp (continuous_id.prodMk continuous_const)).sub
      (L.continuous.comp (continuous_id.prodMk continuous_const)))
    (fun s => exists_sub_eq_zmul (show Circle.exp (L (s, 1)) = Circle.exp (L (s, 0)) by
      rw [hL, hL, hK])) 0 1
  have hd0 : d 0 = G 1 - G 0 := by
    simp only [d, L, isCoveringMap_circleExp.liftHomotopy_zero]
  refine ⟨L.comp ⟨fun t => (1, t), continuous_const.prodMk continuous_id⟩, fun t => ?_, ?_⟩
  · show (Circle.exp (L (1, t)) : ℂ) * _ = _
    rw [hL]
    exact normC_mul F hF (1, t)
  · change L (1, 0) < L (1, 1)
    have : L (1, 1) - L (1, 0) = G 1 - G 0 := hd.symm.trans hd0
    linarith

/-- The mirror of an injective positively winding map does not wind positively. -/
theorem not_windsPos_swap {F : I × I → ℂ} (hF : Function.Injective F) (h : WindsPos F) :
    ¬WindsPos (F ∘ Prod.swap) := by
  rintro ⟨G', hG', hlt'⟩
  obtain ⟨G, hG, hlt⟩ := h
  have hdir : ∀ t, windDir (F ∘ Prod.swap) t = windDir F (σ t) := fun t => by
    simp only [windDir, Function.comp_apply, circPt_symm]
    rfl
  have hm : ∀ t, ∃ m : ℤ, G' t - G (σ t) = m * (2 * π) := fun t =>
    exists_sub_eq_zmul (circle_eq_of_mul_norm (windDir_ne_zero hF (σ t))
      (by rw [← hdir]; exact hG' t) (hG (σ t)))
  have := eq_of_forall_mem_zmul (f := fun t => G' t - G (σ t))
    (G'.continuous.sub (G.continuous.comp continuous_symm)) hm 0 1
  simp only [symm_zero, symm_one] at this
  linarith

/-- An orientation-preserving similarity `p ↦ a + w (p₁ + p₂ i)` winds positively. -/
theorem windsPos_affine (a w : ℂ) :
    WindsPos fun p : I × I => a + w * ((p.1 : ℝ) + (p.2 : ℝ) * Complex.I) := by
  have hD : ∀ t : I, ((((circPt t).1 : ℝ) : ℂ) + ((circPt t).2 : ℝ) * Complex.I) -
      ((((sqCenter.1 : I) : ℝ) : ℂ) + ((sqCenter.2 : I) : ℝ) * Complex.I) =
      ((1 / 4 : ℝ) : ℂ) * Circle.exp (circAngle t) := fun t => by
    rw [Circle.coe_exp]
    apply Complex.ext <;>
      simp [circPt, sqCenter, halfI, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;>
      ring
  have hd : ∀ t, windDir (fun p : I × I => a + w * ((p.1 : ℝ) + (p.2 : ℝ) * Complex.I)) t =
      w * (((1 / 4 : ℝ) : ℂ) * Circle.exp (circAngle t)) := fun t => by
    rw [← hD t]
    simp only [windDir]
    ring
  have hw' : (Circle.exp (Complex.arg w) : ℂ) * ‖w‖ = w := by
    rw [Circle.coe_exp, mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I w
  refine ⟨⟨fun t => circAngle t + Complex.arg w, by unfold circAngle; fun_prop⟩, fun t => ?_, ?_⟩
  · show (Circle.exp (circAngle t + Complex.arg w) : ℂ) * _ = _
    rw [hd, Circle.exp_add, Circle.coe_mul, norm_mul, norm_mul, Circle.norm_coe, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    calc _ = ((Circle.exp (Complex.arg w) : ℂ) * ‖w‖) *
          (((1 / 4 : ℝ) : ℂ) * Circle.exp (circAngle t)) := by push_cast; ring
      _ = _ := by rw [hw']
  · show circAngle ((0 : I) : ℝ) + _ < circAngle ((1 : I) : ℝ) + _
    simp only [circAngle, Icc.coe_zero, Icc.coe_one]
    linarith [pi_pos]

/-- A map `I × I → S¹ × S¹` read in the universal cover `ℝ² = ℂ` through lifts `Θ₁, Θ₂` of the two
angles: `p ↦ Θ₁ p + i Θ₂ p`. -/
def torusLift (Θ₁ Θ₂ : I × I → ℝ) (p : I × I) : ℂ := Θ₁ p + Θ₂ p * Complex.I

/-- `ψ : I × I → S¹ × S¹` has a lift to `ℂ` winding positively. -/
def IsPosTorus (ψ : I × I → Torus) : Prop :=
  ∃ Θ₁ Θ₂ : C(I × I, ℝ), (∀ p, Circle.exp (Θ₁ p) = (ψ p).1) ∧
    (∀ p, Circle.exp (Θ₂ p) = (ψ p).2) ∧ WindsPos (torusLift Θ₁ Θ₂)

theorem torusLift_injective {ψ : I × I → Torus} (hψ : Function.Injective ψ) {Θ₁ Θ₂ : I × I → ℝ}
    (h₁ : ∀ p, Circle.exp (Θ₁ p) = (ψ p).1) (h₂ : ∀ p, Circle.exp (Θ₂ p) = (ψ p).2) :
    Function.Injective (torusLift Θ₁ Θ₂) := by
  intro p q h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [torusLift, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add] at hre him
  exact hψ (Prod.ext (by rw [← h₁ p, ← h₁ q, hre]) (by rw [← h₂ p, ← h₂ q, him]))

/-- Positivity is preserved along isotopies through injective maps. -/
theorem isPosTorus_isotopy (H : C(I × (I × I), Torus)) (hH : ∀ t, Function.Injective (H.curry t))
    (h0 : IsPosTorus (H.curry 0)) : IsPosTorus (H.curry 1) := by
  obtain ⟨Θ₁, Θ₂, h₁, h₂, hw⟩ := h0
  let K₁ : C(I × (I × I), Circle) := ⟨fun x => (H x).1, continuous_fst.comp H.continuous⟩
  let K₂ : C(I × (I × I), Circle) := ⟨fun x => (H x).2, continuous_snd.comp H.continuous⟩
  have K₁_0 : ∀ p, K₁ (0, p) = Circle.exp (Θ₁ p) := fun p => (h₁ p).symm
  have K₂_0 : ∀ p, K₂ (0, p) = Circle.exp (Θ₂ p) := fun p => (h₂ p).symm
  let L₁ := isCoveringMap_circleExp.liftHomotopy K₁ Θ₁ K₁_0
  let L₂ := isCoveringMap_circleExp.liftHomotopy K₂ Θ₂ K₂_0
  have hL₁ : ∀ x, Circle.exp (L₁ x) = K₁ x := fun x =>
    congr_fun (isCoveringMap_circleExp.liftHomotopy_lifts K₁ Θ₁ K₁_0) x
  have hL₂ : ∀ x, Circle.exp (L₂ x) = K₂ x := fun x =>
    congr_fun (isCoveringMap_circleExp.liftHomotopy_lifts K₂ Θ₂ K₂_0) x
  let F : C(I × (I × I), ℂ) := ⟨fun x => L₁ x + L₂ x * Complex.I,
    (Complex.continuous_ofReal.comp L₁.continuous).add
      ((Complex.continuous_ofReal.comp L₂.continuous).mul continuous_const)⟩
  have hF : ∀ t, Function.Injective (F.curry t) := fun t =>
    torusLift_injective (ψ := H.curry t) (Θ₁ := fun p => L₁ (t, p)) (Θ₂ := fun p => L₂ (t, p))
      (hH t) (fun p => hL₁ (t, p)) (fun p => hL₂ (t, p))
  have hF0 : (F.curry 0 : I × I → ℂ) = torusLift Θ₁ Θ₂ := funext fun p => by
    simp only [ContinuousMap.curry_apply, ContinuousMap.coe_mk, F, torusLift, L₁, L₂,
      isCoveringMap_circleExp.liftHomotopy_zero]
  exact ⟨L₁.comp ⟨fun p => (1, p), continuous_const.prodMk continuous_id⟩,
    L₂.comp ⟨fun p => (1, p), continuous_const.prodMk continuous_id⟩, fun p => hL₁ (1, p),
    fun p => hL₂ (1, p), windsPos_isotopy F hF (hF0 ▸ hw)⟩

/-- The mirror of an injective positive map to the torus is not positive. -/
theorem not_isPosTorus_swap {ψ : I × I → Torus} (hψ : Function.Injective ψ) (h : IsPosTorus ψ) :
    ¬IsPosTorus (ψ ∘ Prod.swap) := by
  rintro ⟨Θ₁', Θ₂', h₁', h₂', hw'⟩
  obtain ⟨Θ₁, Θ₂, h₁, h₂, hw⟩ := h
  have hc : ∀ Θ Θ' : C(I × I, ℝ), (∀ p, Circle.exp (Θ' p) = Circle.exp (Θ p.swap)) →
      ∃ m : ℤ, ∀ p, Θ' p = Θ p.swap + m * (2 * π) := by
    intro Θ Θ' hΘ
    have hm : ∀ p, ∃ m : ℤ, Θ' p - Θ p.swap = m * (2 * π) := fun p => exists_sub_eq_zmul (hΘ p)
    obtain ⟨m, hm0⟩ := hm sqCenter
    refine ⟨m, fun p => ?_⟩
    have := eq_of_forall_mem_zmul (Θ'.continuous.sub (Θ.continuous.comp continuous_swap)) hm p
      sqCenter
    simp only [Pi.sub_apply, Function.comp_apply] at this
    linarith
  obtain ⟨m₁, hm₁⟩ := hc Θ₁ Θ₁' fun p => (h₁' p).trans (h₁ p.swap).symm
  obtain ⟨m₂, hm₂⟩ := hc Θ₂ Θ₂' fun p => (h₂' p).trans (h₂ p.swap).symm
  have he : torusLift Θ₁' Θ₂' = fun p => (torusLift Θ₁ Θ₂ ∘ Prod.swap) p +
      (((m₁ * (2 * π) : ℝ) : ℂ) + ((m₂ * (2 * π) : ℝ) : ℂ) * Complex.I) := funext fun p => by
    simp only [torusLift, hm₁, hm₂, Function.comp_apply, Complex.ofReal_add]
    ring
  rw [he, windsPos_add_const] at hw'
  exact not_windsPos_swap (torusLift_injective hψ h₁ h₂) hw hw'

/-- The disc `(s, t) ↦ (z₁ e^{ies}, z₂ e^{iet})` of the torus. -/
def torusDisc (z : Torus) (e : ℝ) : C(I × I, Torus) :=
  ⟨fun p => (z.1 * Circle.exp (e * p.1), z.2 * Circle.exp (e * p.2)),
    (continuous_const.mul ((map_continuous Circle.exp).comp
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))).prodMk
      (continuous_const.mul ((map_continuous Circle.exp).comp
        (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))⟩

theorem torusDisc_zero (z : Torus) (e : ℝ) : torusDisc z e (0, 0) = z := by
  simp [torusDisc]

theorem isPosTorus_torusDisc (z : Torus) (e : ℝ) : IsPosTorus (torusDisc z e) := by
  refine ⟨⟨fun p => Complex.arg z.1 + e * p.1, by fun_prop⟩,
    ⟨fun p => Complex.arg z.2 + e * p.2, by fun_prop⟩, fun p => ?_, fun p => ?_, ?_⟩
  · simp only [torusDisc, ContinuousMap.coe_mk, Circle.exp_add, Circle.exp_arg]
  · simp only [torusDisc, ContinuousMap.coe_mk, Circle.exp_add, Circle.exp_arg]
  · have : torusLift (fun p : I × I => Complex.arg z.1 + e * p.1)
        (fun p : I × I => Complex.arg z.2 + e * p.2) =
        fun p : I × I => ((Complex.arg z.1 : ℂ) + Complex.arg z.2 * Complex.I) +
          (e : ℂ) * ((p.1 : ℝ) + (p.2 : ℝ) * Complex.I) := funext fun p => by
      simp only [torusLift, Complex.ofReal_add, Complex.ofReal_mul]
      ring
    exact this ▸ windsPos_affine _ _

theorem circle_mul_exp_inj {e : ℝ} (he : 0 < e) (he' : e < 1) {z : Circle} {a b : I}
    (h : z * Circle.exp (e * a) = z * Circle.exp (e * b)) : a = b := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (mul_left_cancel h)
  have hp := a.2
  have hq := b.2
  have hm0 : m = 0 := by
    by_contra hm0
    have h1m : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    have hpi := two_le_pi
    have hb : |(m : ℝ) * (2 * π)| ≤ |e| := by
      rw [show (m : ℝ) * (2 * π) = e * (a - b) by linarith, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg e)
        (abs_le.2 ⟨by linarith [hp.1, hq.2], by linarith [hp.2, hq.1]⟩)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_of_pos he] at hb
    nlinarith
  rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
  exact Subtype.ext (mul_left_cancel₀ he.ne' hm)

theorem torusDisc_injective (z : Torus) {e : ℝ} (he : 0 < e) (he' : e < 1) :
    Function.Injective (torusDisc z e) := fun _ _ h =>
  Prod.ext (circle_mul_exp_inj he he' (congrArg Prod.fst h))
    (circle_mul_exp_inj he he' (congrArg Prod.snd h))

/-- A short arc from `c ≠ 1` does not reach `1`. -/
theorem mul_exp_ne_one {c : Circle} {e : ℝ} (he : 0 < e) (hec : e < ‖(c : ℂ) - 1‖) (s : I) :
    c * Circle.exp (e * s) ≠ 1 := by
  intro hs
  have h2 : (c : ℂ) = Complex.exp (Complex.I * ↑(-(e * s))) := by
    rw [eq_inv_of_mul_eq_one_left hs, ← Circle.exp_neg, Circle.coe_exp, mul_comm Complex.I]
  have hb := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(e * s))
  rw [← h2, Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg he.le s.2.1)] at hb
  nlinarith [s.2.2]

theorem exists_torusDisc_ne {y : Torus} (hy : y ≠ (1, 1)) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ ∀ p, torusDisc y e p ≠ (1, 1) := by
  by_cases h1 : y.1 = 1
  · have h2 : y.2 ≠ 1 := fun h2 => hy (Prod.ext h1 h2)
    have hδ : 0 < ‖(y.2 : ℂ) - 1‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 fun h => h2 (Circle.ext (by simpa using h)))
    refine ⟨min (1 / 2) (‖(y.2 : ℂ) - 1‖ / 2), lt_min (by norm_num) (by linarith),
      by linarith [min_le_left (1 / 2 : ℝ) (‖(y.2 : ℂ) - 1‖ / 2)], fun p hp => ?_⟩
    exact mul_exp_ne_one (lt_min (by norm_num) (by linarith))
      (by linarith [min_le_right (1 / 2 : ℝ) (‖(y.2 : ℂ) - 1‖ / 2)]) p.2 (congrArg Prod.snd hp)
  · have hδ : 0 < ‖(y.1 : ℂ) - 1‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 fun h => h1 (Circle.ext (by simpa using h)))
    refine ⟨min (1 / 2) (‖(y.1 : ℂ) - 1‖ / 2), lt_min (by norm_num) (by linarith),
      by linarith [min_le_left (1 / 2 : ℝ) (‖(y.1 : ℂ) - 1‖ / 2)], fun p hp => ?_⟩
    exact mul_exp_ne_one (lt_min (by norm_num) (by linarith))
      (by linarith [min_le_right (1 / 2 : ℝ) (‖(y.1 : ℂ) - 1‖ / 2)]) p.1 (congrArg Prod.fst hp)

theorem inl_mem_carrier {z : Torus} (hz : z ≠ (1, 1)) :
    (Sum.inl z : Torus ⊕ Torus) ∈ twoTori.carrier := by
  simpa [PuncturedSurface.carrier, twoTori] using hz

theorem ne_of_inl_mem_carrier {z : Torus} (hz : (Sum.inl z : Torus ⊕ Torus) ∈ twoTori.carrier) :
    z ≠ (1, 1) := by
  simpa [PuncturedSurface.carrier, twoTori] using hz

/-- Folding the two tori onto one. -/
def fold : C(twoTori.carrier, Torus) :=
  ⟨fun x => Sum.elim id id x.1, (continuous_id.sumElim continuous_id).comp continuous_subtype_val⟩

/-- A connected injective family in the two tori stays in one of them, so its fold is
injective. -/
theorem fold_comp_injective {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {g : Y → twoTori.carrier} (hg : Continuous g) (hi : Function.Injective g) :
    Function.Injective (fold ∘ g) := by
  intro a b h
  have hs : ((g a).1).isLeft = ((g b).1).isLeft :=
    PreconnectedSpace.constant ‹_› (continuous_isLeft.comp (continuous_subtype_val.comp hg))
  apply hi
  apply Subtype.ext
  simp only [Function.comp_apply, fold, ContinuousMap.coe_mk] at h
  rcases ha : (g a).1 with x | x <;> rcases hb : (g b).1 with y | y <;>
    rw [ha, hb] at h hs <;> simp_all

/-- The orientation of the two tori lifted from `ℝ² = ℂ`. -/
def twoToriOrientation : DiscOrientation twoTori.carrier where
  discs := {φ | IsEmbedding φ ∧ IsPosTorus (fold ∘ φ)}
  isEmbedding _ h := h.1
  isotopy_mem H hH h0 := ⟨hH 1, isPosTorus_isotopy (fold.comp H)
    (fun t => fold_comp_injective (H.curry t).continuous (hH t).injective) h0.2⟩
  covers := by
    rintro ⟨y | y, hy⟩
    · obtain ⟨e, he, he', hne⟩ := exists_torusDisc_ne (ne_of_inl_mem_carrier hy)
      let φ : C(I × I, twoTori.carrier) :=
        ⟨fun p => ⟨Sum.inl (torusDisc y e p), inl_mem_carrier (hne p)⟩,
          (continuous_inl.comp (torusDisc y e).continuous).subtype_mk _⟩
      refine ⟨φ, ⟨(φ.continuous.isClosedEmbedding fun p q h => torusDisc_injective y he he'
        (Sum.inl_injective (congrArg Subtype.val h))).isEmbedding,
        isPosTorus_torusDisc y e⟩, ?_⟩
      have : φ (0, 0) = ⟨Sum.inl y, hy⟩ := Subtype.ext (congrArg Sum.inl (torusDisc_zero y e))
      rw [this]
    · let φ : C(I × I, twoTori.carrier) :=
        ⟨fun p => ⟨Sum.inr (torusDisc y (1 / 2) p), inr_mem_carrier _⟩,
          (continuous_inr.comp (torusDisc y (1 / 2)).continuous).subtype_mk _⟩
      refine ⟨φ, ⟨(φ.continuous.isClosedEmbedding fun p q h => torusDisc_injective y
        (by norm_num) (by norm_num) (Sum.inr_injective (congrArg Subtype.val h))).isEmbedding,
        isPosTorus_torusDisc y (1 / 2)⟩, ?_⟩
      have : φ (0, 0) = ⟨Sum.inr y, hy⟩ :=
        Subtype.ext (congrArg Sum.inr (torusDisc_zero y (1 / 2)))
      rw [this]
  swap_notMem φ h h' :=
    not_isPosTorus_swap (fold_comp_injective φ.continuous h.1.injective) h.2 h'.2

end Orientation

end QT.Witnesses.Skein.Teichmuller.Kashaev
