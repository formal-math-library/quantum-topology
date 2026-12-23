import Canon.Skein.Teichmuller.Kashaev.RootOfUnity
import Canon.Skein.Teichmuller.Kashaev.RootOfUnity.Sanity
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

open CombinatorialTriangulation (triangleEdge)

noncomputable section

namespace QT.Witnesses.Skein.Teichmuller.Kashaev.RootOfUnity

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

section Flip

open Set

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

/-- Inverting `ang s` is reflecting `s` in `1/2`: `(ang s)⁻¹ = ang (1 - s)`. -/
theorem ang_inv_eq_one_sub (s : ℝ) : (ang s)⁻¹ = ang (1 - s) := by
  simp only [ang, ← Circle.exp_neg]
  exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩

/-- Every point of the once-punctured torus lies on a decorated triangle of any decorated ideal
triangulation of it. -/
theorem exists_decoratedFace (τ : torusPunctured.DecoratedIdealTriangulation)
    (z : torusPunctured.carrier) : ∃ f x, τ.decoratedFace f x = z := by
  obtain ⟨⟨f, y, hy⟩, rfl⟩ := τ.triangulation.2.isQuotientMap.surjective z
  refine ⟨f, ⟨⟨fun j => y.1 (j + τ.corner f), fun _ => y.2.1 _, ?_⟩, fun j => hy _⟩, ?_⟩
  · rw [← y.2.2]
    exact Fintype.sum_equiv (Equiv.addRight _) _ _ fun _ => rfl
  · exact congrArg τ.triangulation.2.toFun (Sigma.ext rfl (heq_of_eq (Subtype.ext
      (Subtype.ext (funext fun j => by simp)))))

/-- The two decorated triangles of `flipTarget` cover what those of `flipSource` cover: the
whole once-punctured torus. -/
theorem flip_range_union :
    range (flipTarget.decoratedFace (0 : Fin 2)) ∪
        range (flipTarget.decoratedFace (1 : Fin 2)) =
      range (flipSource.decoratedFace (0 : Fin 2)) ∪
        range (flipSource.decoratedFace (1 : Fin 2)) := by
  have hS : ∀ z, z ∈ range (flipSource.decoratedFace (0 : Fin 2)) ∪
      range (flipSource.decoratedFace (1 : Fin 2)) := by
    intro z
    obtain ⟨f, x, hx⟩ : ∃ (f : Fin 2) (x : ↥CombinatorialTriangulation.idealTriangle),
        flipSource.decoratedFace f x = z := exists_decoratedFace flipSource z
    fin_cases f
    · exact Or.inl ⟨x, hx⟩
    · exact Or.inr ⟨x, hx⟩
  have hT : ∀ z, z ∈ range (flipTarget.decoratedFace (0 : Fin 2)) ∪
      range (flipTarget.decoratedFace (1 : Fin 2)) := by
    intro z
    obtain ⟨f, x, hx⟩ : ∃ (f : Fin 2) (x : ↥CombinatorialTriangulation.idealTriangle),
        flipTarget.decoratedFace f x = z := exists_decoratedFace flipTarget z
    fin_cases f
    · exact Or.inl ⟨x, hx⟩
    · exact Or.inr ⟨x, hx⟩
  ext z
  exact iff_of_true (hT z) (hS z)

/-- Near the distinguished corner of the face `0` of `flipSource`, its points lie in the face `0`
of `flipTarget`, near that face's distinguished corner. -/
theorem flip_star_source :
    ∀ ε > (0 : ℝ), ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ p : ↥CombinatorialTriangulation.idealTriangle,
      1 - δ < p.1.1 0 → ∃ q : ↥CombinatorialTriangulation.idealTriangle, 1 - ε < q.1.1 0 ∧
        flipTarget.decoratedFace (0 : Fin 2) q = flipSource.decoratedFace (0 : Fin 2) p := by
  intro ε hε
  refine ⟨min (ε / 2) (1 / 2), ⟨lt_min (by linarith) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num)⟩, fun p hp => ?_⟩
  have h1 := min_le_left (ε / 2) (1 / 2)
  have h2 := min_le_right (ε / 2) (1 / 2)
  have a0 := p.1.2.1 0
  have a1 := p.1.2.1 1
  have a2 := p.1.2.1 2
  have hs := sum_three p.1
  have hp0 : p.1.1 0 < 1 := lt_of_le_of_ne (by linarith) (p.2 0)
  refine ⟨⟨mk3 (p.1.1 0 - p.1.1 2) (p.1.1 1 + p.1.1 2) (p.1.1 2) (by linarith) (by linarith) a2
    (by linarith), ?_⟩, ?_, ?_⟩
  · simp only [CombinatorialTriangulation.idealTriangle, Set.mem_ofPred_eq]
    intro j
    fin_cases j <;> simp [mk3] <;> intro h <;> linarith
  · simp [mk3]
    linarith
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · change ang (sq 0 _).2 = ang (sq 0 _).1
      congr 1
    · change (ang (sq 0 _).1)⁻¹ = ang (sq 0 _).2
      refine (ang_inv_eq_one_sub _).trans ?_
      congr 1
      simp [sq, mk3, incl, Sigma.map, flipSource, flipTarget]
      linarith

/-- Near the distinguished corner of the face `1` of `flipTarget`, its points lie in the face `0`
of `flipSource`, near that face's corner `1`. -/
theorem flip_star_target :
    ∀ ε > (0 : ℝ), ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ q : ↥CombinatorialTriangulation.idealTriangle,
      1 - δ < q.1.1 0 → ∃ p : ↥CombinatorialTriangulation.idealTriangle, 1 - ε < p.1.1 1 ∧
        flipSource.decoratedFace (0 : Fin 2) p = flipTarget.decoratedFace (1 : Fin 2) q := by
  intro ε hε
  refine ⟨min (ε / 2) (1 / 2), ⟨lt_min (by linarith) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num)⟩, fun q hq => ?_⟩
  have h1 := min_le_left (ε / 2) (1 / 2)
  have h2 := min_le_right (ε / 2) (1 / 2)
  have a0 := q.1.2.1 0
  have a1 := q.1.2.1 1
  have a2 := q.1.2.1 2
  have hs := sum_three q.1
  have hq0 : q.1.1 0 < 1 := lt_of_le_of_ne (by linarith) (q.2 0)
  refine ⟨⟨mk3 (q.1.1 2) (q.1.1 0 - q.1.1 2) (1 - q.1.1 0) a2 (by linarith) (by linarith)
    (by ring), ?_⟩, ?_, ?_⟩
  · simp only [CombinatorialTriangulation.idealTriangle, Set.mem_ofPred_eq]
    intro j
    fin_cases j <;> simp [mk3] <;> intro h <;> linarith
  · simp [mk3]
    linarith
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · change ang (sq 0 _).1 = ang (sq 1 _).2
      congr 1
      simp [sq, mk3, incl, Sigma.map, flipSource, flipTarget]
    · change ang (sq 0 _).2 = (ang (sq 1 _).1)⁻¹
      refine Eq.trans ?_ (ang_inv_eq_one_sub _).symm
      congr 1

theorem flip_isDecoratedFlip :
    flipSource.IsDecoratedFlip flipTarget (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) := by
  have eS := edge_eq
  have eT := flipTarget_edge
  refine ⟨(by decide : (0 : Fin 2) ≠ 1), (by decide : (0 : Fin 2) ≠ 1), rfl, rfl, ?_, ?_, ?_, ?_,
    ?_, ⟨Equiv.refl _, fun f => absurd f.2.2 ((by decide : ∀ f : Fin 2, f ≠ 0 → ¬ f ≠ 1) f.1
      f.2.1)⟩, flip_range_union, flip_star_source, flip_star_target⟩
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

end Flip

section Pauli

open ClockShiftAlgebra ClockShiftSanity MulOpposite

local notation "ℝ₊" => {x : ℝ // 0 < x}

/-- `M(τ)` of the two triangles of the once-punctured torus at `N = 2`, `ω = -1`. -/
abbrev M2 : Type := ClockShiftAlgebra (Fin 2) (-1) 2

local notation "g" t:max i:max => (gen ((t : Fin 2), (i : Fin 2)) : M2)

theorem g_sq (t i : Fin 2) : g t i * g t i = 1 := by
  rw [← pow_two]; exact clockShift_relations.2.2 _

theorem g_sq' (t i : Fin 2) (z : M2) : g t i * (g t i * z) = z := by
  rw [← mul_assoc, g_sq, one_mul]

theorem g_anti (t : Fin 2) : g t 1 * g t 0 = (-1 : ℂ) • (g t 0 * g t 1) := by
  rw [clockShift_relations.1 t, smul_smul]; norm_num

theorem g_anti' (t : Fin 2) (z : M2) :
    g t 1 * (g t 0 * z) = (-1 : ℂ) • (g t 0 * (g t 1 * z)) := by
  rw [← mul_assoc, g_anti, smul_mul_assoc, mul_assoc]

theorem g_cross (i j : Fin 2) : g 1 i * g 0 j = g 0 j * g 1 i :=
  clockShift_relations.2.1 1 0 i j (by decide)

theorem g_cross' (i j : Fin 2) (z : M2) : g 1 i * (g 0 j * z) = g 0 j * (g 1 i * z) := by
  rw [← mul_assoc, g_cross, mul_assoc]

/-- `Aᵐᵒᵖ` with `ℂ` acting through complex conjugation: an antilinear anti-homomorphism out of
`A` is a `ℂ`-algebra map into it. -/
def ConjOp (A : Type) : Type := Aᵐᵒᵖ

instance (A : Type) [Ring A] : Ring (ConjOp A) := inferInstanceAs (Ring Aᵐᵒᵖ)

instance (A : Type) [Ring A] [Algebra ℂ A] : Algebra ℂ (ConjOp A) :=
  RingHom.toAlgebra' ((algebraMap ℂ Aᵐᵒᵖ).comp (starRingEnd ℂ)) fun c x =>
    Algebra.commutes (R := ℂ) (A := Aᵐᵒᵖ) (starRingEnd ℂ c) x

/-- `a ↦ aᵒᵖ` into `ConjOp A`. -/
def toConjOp {A : Type} (a : A) : ConjOp A := op a

/-- `zᵒᵖ ↦ z` out of `ConjOp A`. -/
def ofConjOp {A : Type} (z : ConjOp A) : A := unop z

theorem unop_toConjOp {A : Type} (a : A) : ofConjOp (toConjOp a) = a := rfl

theorem conjOp_unop_mul {A : Type} [Ring A] (z w : ConjOp A) :
    ofConjOp (z * w : ConjOp A) = ofConjOp w * ofConjOp z := rfl

theorem conjOp_unop_add {A : Type} [Ring A] (z w : ConjOp A) :
    ofConjOp (z + w : ConjOp A) = ofConjOp z + ofConjOp w := rfl

theorem conjOp_unop_one {A : Type} [Ring A] : ofConjOp (1 : ConjOp A) = 1 := rfl

theorem conjOp_unop_smul {A : Type} [Ring A] [Algebra ℂ A] (c : ℂ) (z : ConjOp A) :
    ofConjOp (c • z : ConjOp A) = starRingEnd ℂ c • ofConjOp z := by
  change unop z * algebraMap ℂ A (starRingEnd ℂ c) = _
  rw [← Algebra.commutes, ← Algebra.smul_def]; rfl

theorem conjOp_unop_algebraMap {A : Type} [Ring A] [Algebra ℂ A] (c : ℂ) :
    ofConjOp (algebraMap ℂ (ConjOp A) c) = algebraMap ℂ A (starRingEnd ℂ c) := rfl

theorem conjOp_unop_injective {A : Type} : Function.Injective (ofConjOp : ConjOp A → A) :=
  unop_injective

/-- `ťᵢ ↦ ťᵢ`, as a `ℂ`-algebra map `M(τ) → M(τ)ᵐᵒᵖ` antilinear in `ℂ`. -/
def starHom : M2 →ₐ[ℂ] ConjOp M2 :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ fun p => toConjOp (gen p : M2), by
    rintro _ _ (⟨t, rfl, rfl⟩ | ⟨t, t', i, j, htt, rfl, rfl⟩ | ⟨p, rfl, rfl⟩) <;>
      apply conjOp_unop_injective <;>
      simp only [map_mul, map_smul, map_pow, map_one, FreeAlgebra.lift_ι_apply, conjOp_unop_mul,
        conjOp_unop_smul, conjOp_unop_one, unop_toConjOp]
    · rw [show starRingEnd ℂ (-1) = -1 by simp]
      fin_cases t
      · exact g_anti 0
      · exact g_anti 1
    · exact clockShift_relations.2.1 t' t j i htt.symm
    · rw [pow_two, conjOp_unop_mul, unop_toConjOp, ← pow_two]; exact clockShift_relations.2.2 p⟩

theorem starHom_gen (p : Fin 2 × Fin 2) : starHom (gen p) = toConjOp (gen p : M2) := by
  simp only [starHom, gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- Kashaev's `*`-structure on `M(τ)` of the two triangles of the once-punctured torus at `N = 2`,
`ω = -1`: the antilinear anti-automorphism `ťᵢ^* = ťᵢ⁻¹ = ťᵢ` (on the Pauli pairs, the Hermitian
adjoint).
Catalogue: qt-def-the-algebra-structure-on-m-tau. -/
def pauliStar : StarStructure (Fin 2) (-1) 2 where
  toRingHom := starHom.toRingHom
  map_smul c x := by
    change ofConjOp (starHom (c • x)) = starRingEnd ℂ c • ofConjOp (starHom x)
    rw [map_smul, conjOp_unop_smul]
  star_star x := by
    change ofConjOp (starHom (ofConjOp (starHom x))) = x
    obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (clockShiftRel (Fin 2) (-1) 2) x
    induction a using FreeAlgebra.induction with
    | grade0 c =>
      rw [AlgHom.commutes, AlgHom.commutes, conjOp_unop_algebraMap, AlgHom.commutes,
        conjOp_unop_algebraMap, starRingEnd_self_apply]
    | grade1 p =>
      change ofConjOp (starHom (ofConjOp (starHom (gen p)))) = gen p
      rw [starHom_gen, unop_toConjOp, starHom_gen, unop_toConjOp]
    | mul a b ha hb =>
      rw [map_mul, map_mul, conjOp_unop_mul, map_mul, conjOp_unop_mul, ha, hb]
    | add a b ha hb =>
      rw [map_add, map_add, conjOp_unop_add, map_add, conjOp_unop_add, ha, hb]
  map_gen p := by
    change ofConjOp (starHom (gen p)) * gen p = 1
    rw [starHom_gen, unop_toConjOp, ← pow_two]; exact clockShift_relations.2.2 p

theorem halfPower_mul_self : halfPower (-1) 2 * halfPower (-1) 2 = -1 := by
  rw [← pow_two]; exact halfPower_sq

/-- The images of the generators under `M(τ_t · τ)`, `t = 1`. -/
def decImg (p : Fin 2 × Fin 2) : M2 :=
  ![![g 0 0, g 0 1], ![halfPower (-1) 2 • (g 1 0 ^ (2 - 1) * g 1 1), g 1 0 ^ (2 - 1)]] p.1 p.2

/-- `M(τ_t · τ)` on the two triangles of the once-punctured torus at `N = 2`, `ω = -1`, for the
change of decoration in the triangle `t = 1`: `ť' ↦ (ω^{1/2} ť₁⁻¹ ť₂, ť₁⁻¹)`,
`ω^{1/2} = ±i`, the other triangle kept.
Catalogue: qt-con-the-morphisms-c-tau-tau-and-the-algebra-isomorphisms-m-h-tau. -/
def pauliDecorationChange : DecorationChange (Fin 2) (-1) 2 (halfPower (-1) 2) 1 where
  toAlgHom := RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ decImg, by
    rintro _ _ (⟨t, rfl, rfl⟩ | ⟨t, t', i, j, htt, rfl, rfl⟩ | ⟨p, rfl, rfl⟩) <;>
      simp only [map_mul, map_smul, map_pow, map_one, FreeAlgebra.lift_ι_apply]
    · fin_cases t <;> simp [decImg] <;>
        (simp only [mul_add, add_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, smul_add,
          mul_one, one_mul, g_sq, g_sq', g_anti, g_anti', g_cross, g_cross', smul_smul]) <;> module
    · fin_cases t <;> fin_cases t' <;> fin_cases i <;> fin_cases j <;>
        simp (config := { decide := true }) at htt ⊢ <;> simp [decImg] <;>
        (simp only [mul_add, add_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, smul_add,
          mul_one, one_mul, g_sq, g_sq', g_anti, g_anti', g_cross, g_cross', smul_smul])
    · obtain ⟨t, i⟩ := p
      fin_cases t <;> fin_cases i <;> simp [decImg, pow_two] <;>
        (simp only [mul_add, add_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, smul_add,
          mul_one, one_mul, g_sq, g_sq', g_anti, g_anti', g_cross, g_cross', smul_smul])
      rw [← mul_assoc, halfPower_mul_self]; norm_num⟩
  map_other x hx i := by
    fin_cases x
    · fin_cases i <;> simp [gen, decImg, RingQuot.liftAlgHom_mkAlgHom_apply]
    · exact absurd rfl hx
  map_fst := by simp [gen, decImg, RingQuot.liftAlgHom_mkAlgHom_apply]
  map_snd := by simp [gen, decImg, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- `s = a x̌₂ + b x̌₁ y̌₂`, the image of `x̌'₂` (`a = 1/√(1 + h²)`, `b = h/√(1 + h²)`). -/
def sAB (a b : ℂ) : M2 := a • g 0 1 + b • (g 0 0 * g 1 1)

theorem sAB_mul_self {a b : ℂ} (hab : a * a + b * b = 1) : sAB a b * sAB a b = 1 := by
  rw [sAB]
  simp only [mul_add, add_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, smul_add,
    mul_one, one_mul, g_sq, g_sq', g_anti, g_anti', g_cross, g_cross', smul_smul]
  calc _ = (a * a + b * b) • (1 : M2) := by module
    _ = 1 := by rw [hab, one_smul]

theorem sAB_mul_self' {a b : ℂ} (hab : a * a + b * b = 1) (z : M2) :
    sAB a b * (sAB a b * z) = z := by
  rw [← mul_assoc, sAB_mul_self hab, one_mul]

/-- The images of the generators of `M(τ^e)` under `M_h(τ^e · τ)`: `x̌' ↦ (x̌₁ y̌₁, s)`,
`y̌' ↦ (y̌₁ x̌₂ s⁻¹, y̌₂ s⁻¹)`, `s⁻¹ = s`. -/
def flipImg (a b : ℂ) (p : Fin 2 × Fin 2) : M2 :=
  ![![g 0 0 * g 1 0, sAB a b], ![g 1 0 * g 0 1 * sAB a b, g 1 1 * sAB a b]] p.1 p.2

/-- `M_h(τ^e · τ)` as an algebra map, for `a² + b² = 1`. -/
def flipAlg {a b : ℂ} (hab : a * a + b * b = 1) : M2 →ₐ[ℂ] M2 :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ (flipImg a b), by
    have h1 := sAB_mul_self hab
    rintro _ _ (⟨t, rfl, rfl⟩ | ⟨t, t', i, j, htt, rfl, rfl⟩ | ⟨p, rfl, rfl⟩) <;>
      simp only [map_mul, map_smul, map_pow, map_one, FreeAlgebra.lift_ι_apply]
    · fin_cases t <;> simp [flipImg, sAB] <;>
        (simp only [mul_add, add_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, smul_add,
          mul_one, one_mul, g_sq, g_sq', g_anti, g_anti', g_cross, g_cross', smul_smul]) <;> module
    · fin_cases t <;> fin_cases t' <;> fin_cases i <;> fin_cases j <;>
        simp (config := { decide := true }) at htt ⊢ <;> simp [flipImg, sAB] <;>
        (simp only [mul_add, add_mul, mul_assoc, smul_mul_assoc, mul_smul_comm, smul_add,
          mul_one, one_mul, g_sq, g_sq', g_anti, g_anti', g_cross, g_cross', smul_smul]) <;> module
    · obtain ⟨t, i⟩ := p
      fin_cases t <;> fin_cases i <;> simp [flipImg, pow_two]
      all_goals try simp only [mul_assoc, h1]
      all_goals (try simp only [sAB]); (simp only [mul_add, add_mul, mul_assoc, smul_mul_assoc,
        mul_smul_comm, smul_add, mul_one, one_mul, g_sq, g_sq', g_anti, g_anti', g_cross,
        g_cross', smul_smul])
      all_goals exact (show _ = (a * a + b * b) • (1 : M2) by module).trans (by rw [hab, one_smul])⟩

theorem flipAlg_gen {a b : ℂ} (hab : a * a + b * b = 1) (p : Fin 2 × Fin 2) :
    flipAlg hab (gen p) = flipImg a b p := by
  simp only [flipAlg, gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- `h_{x,y}` of the flip at `N = 2`. -/
def flipH (c : Fin 2 × Fin 2 → ℝ₊) : ℝ := flipParameter 2 c 0 1

/-- `1/√(1 + h_{x,y}²)`. -/
def flipR (c : Fin 2 × Fin 2 → ℝ₊) : ℝ := ((1 + flipH c ^ 2) ^ ((2 : ℕ) : ℝ)⁻¹)⁻¹

theorem flip_hab (c : Fin 2 × Fin 2 → ℝ₊) :
    (flipR c : ℂ) * flipR c + (flipR c * flipH c : ℂ) * (flipR c * flipH c) = 1 := by
  have hpos : 0 < 1 + flipH c ^ 2 := by positivity
  have hu : ((1 + flipH c ^ 2) ^ ((2 : ℕ) : ℝ)⁻¹) ^ 2 = 1 + flipH c ^ 2 :=
    Real.rpow_inv_natCast_pow hpos.le two_ne_zero
  have hu0 : (1 + flipH c ^ 2) ^ ((2 : ℕ) : ℝ)⁻¹ ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  have key : flipR c * flipR c + (flipR c * flipH c) * (flipR c * flipH c) = 1 := by
    rw [flipR]
    generalize (1 + flipH c ^ 2) ^ ((2 : ℕ) : ℝ)⁻¹ = u at hu hu0 ⊢
    field_simp
    linear_combination -hu
  exact_mod_cast key

open PuncturedSurface.DecoratedIdealTriangulation in
/-- Kashaev's `M_h(τ^e · τ)` at `N = 2`, `ω = -1` for the flip of the diagonal of the decorated
once-punctured torus: `x̌' ↦ (x̌₁ y̌₁, s)`, `y̌' ↦ (y̌₁ x̌₂ s⁻¹, y̌₂ s⁻¹)`,
`s = (x̌₂ + h x̌₁ y̌₂)/√(1 + h²)`, `h = h_{x,y}`; `s² = 1` since `x̌₂` and `x̌₁ y̌₂` anticommute.
Catalogue: qt-con-the-morphisms-c-tau-tau-and-the-algebra-isomorphisms-m-h-tau. -/
def pauliCompactFlip : flipSource.CompactElementaryMove (-1) 2 flip_isDecoratedFlip where
  toAlgHom c := flipAlg (flip_hab c)
  map_other _ f := absurd f.2.2 ((by decide : ∀ f : Fin 2, f ≠ 0 → ¬ f ≠ 1) f.1 f.2.1)
  map_x'_fst c := flipAlg_gen (flip_hab c) (0, 0)
  map_x'_snd c := by
    refine (flipAlg_gen (flip_hab c) (0, 1)).trans ?_
    change sAB _ _ = _
    rw [sAB, smul_add, smul_smul]
    rfl
  map_y'_fst c := by
    refine (congrArg₂ (· * ·) (flipAlg_gen (flip_hab c) (1, 0))
      (flipAlg_gen (flip_hab c) (0, 1))).trans ?_
    change g 1 0 * g 0 1 * sAB _ _ * sAB _ _ = g 1 0 * g 0 1
    rw [mul_assoc _ (sAB _ _), sAB_mul_self (flip_hab c), mul_one]
  map_y'_snd c := by
    refine (congrArg₂ (· * ·) (flipAlg_gen (flip_hab c) (1, 1))
      (flipAlg_gen (flip_hab c) (0, 1))).trans ?_
    change g 1 1 * sAB _ _ * sAB _ _ = g 1 1
    rw [mul_assoc, sAB_mul_self (flip_hab c), mul_one]

end Pauli

end QT.Witnesses.Skein.Teichmuller.Kashaev.RootOfUnity
