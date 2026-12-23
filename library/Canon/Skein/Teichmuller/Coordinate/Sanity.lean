import Canon.Skein.Teichmuller.Coordinate
import Canon.Skein.Teichmuller.Decorated.Sanity
import Canon.Skein.Surface.Triangulation.Ideal
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section

open Set CombinatorialTriangulation Classical
open PuncturedSurface PuncturedSurface.DecoratedIdealTriangulation

local notation "ℝ₊" => {x : ℝ // 0 < x}

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {S : PuncturedSurface 𝓝 F}

namespace CoordinateSanity

section TorusTriangulation

open unitInterval Real Topology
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

/-- The angle map is continuous. -/
theorem continuous_ang : Continuous ang := Circle.exp.continuous.comp (by fun_prop)

/-- `e^{2πi·0} = 1`. -/
theorem ang_zero : ang 0 = 1 := by simp [ang]

/-- `e^{2πi·1} = 1`. -/
theorem ang_one : ang 1 = 1 := by simp [ang]

/-- On `[0, 1]` the angle map identifies only `0` and `1`. -/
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

/-- On `[0, 1]` the angle map hits `1` only at `0` and `1`. -/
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

/-- Every point of the circle is hit from `[0, 1)`. -/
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

/-- Face `0` is the lower-right half of the square. -/
theorem sq_zero (x : stdSimplex ℝ (Fin 3)) : sq 0 x = (x.1 1 + x.1 2, x.1 2) := rfl

/-- Face `1` is the upper-left half of the square. -/
theorem sq_one (x : stdSimplex ℝ (Fin 3)) : sq 1 x = (x.1 0, 1 - x.1 2) := rfl

/-- The barycentric coordinates sum to `1`. -/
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

/-- The gluing map, coordinatewise. -/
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

/-- The identifications of `[0, 1]` made by the angle map. -/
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

/-- Points of the triangle with equal coordinates are equal. -/
theorem ext3 {x y : stdSimplex ℝ (Fin 3)} (h0 : x.1 0 = y.1 0) (h1 : x.1 1 = y.1 1)
    (h2 : x.1 2 = y.1 2) : x = y :=
  Subtype.ext (funext fun j => by fin_cases j <;> assumption)

/-- The once-punctured torus is the torus minus `(1, 1)`. -/
theorem mem_carrier {z : Torus} : z ∈ torusPunctured.carrier ↔ z ≠ (1, 1) := by
  simp [PuncturedSurface.carrier, torusPunctured]

/-- The faces minus their vertices inside the faces. -/
def incl : torusΔ.CutSurface → Σ _ : Fin 2, stdSimplex ℝ (Fin 3) :=
  Sigma.map id fun _ => Subtype.val

/-- The open ideal triangles carry the subspace topology. -/
theorem isInducing_incl : IsInducing incl :=
  (isInducing_sigmaMap Function.injective_id).2 fun _ => IsInducing.subtypeVal

/-- A point not sent to the puncture lies in an open ideal triangle. -/
theorem mem_range_incl {k : Σ _ : Fin 2, stdSimplex ℝ (Fin 3)} (hk : torusMap k ≠ (1, 1)) :
    k ∈ range incl :=
  ⟨⟨k.1, k.2, fun _ hj => hk (torusMap_vertex k.1 k.2 hj)⟩, rfl⟩

/-- The gluing map of the two ideal triangles onto the once-punctured torus. -/
def realMap : C(torusΔ.CutSurface, torusPunctured.carrier) where
  toFun p := ⟨torusMap (incl p), mem_carrier.2 (torusMap_ne p.1 p.2.1 p.2.2)⟩
  continuous_toFun := (torusMap.continuous.comp
    (continuous_sigma_map.2 fun _ => continuous_subtype_val)).subtype_mk _

/-- The gluing map is closed. -/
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

/-- The gluing map is onto the once-punctured torus. -/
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

/-- The gluing map is injective on each open ideal triangle. -/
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

/-- Points of the two faces with one image lie on glued sides. -/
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

end TorusTriangulation

/-- The ideal triangulation of the once-punctured torus, with reducible combinatorics. -/
abbrev T₀ : torusPunctured.IdealTriangulation := ⟨torusΔ, torusRealization⟩

/-- The form of a positive torus bundle is invariant under the structure group: translating the
point by `g` and pushing the tangent vectors forward by `g` does not change it. -/
theorem form_translate {X G : Type*} [CommGroup G] (B : PositiveTorusBundle X G) (g : G)
    (c : X → ℝ₊) (v w : X → ℝ) :
    B.form (B.structureHom g * c) (fun x => (B.structureHom g x : ℝ) * v x)
      (fun x => (B.structureHom g x : ℝ) * w x) = B.form c v w := by
  have key : ∀ u : X → ℝ, (LinearMap.pi fun x => ((B.structureHom g * c) x : ℝ)⁻¹ •
      LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) x) (fun x => (B.structureHom g x : ℝ) * u x) =
      (LinearMap.pi fun x => (c x : ℝ)⁻¹ • LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) x) u := by
    intro u; funext x
    simp only [LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply, Pi.mul_apply,
      Positive.val_mul, smul_eq_mul]
    have := (B.structureHom g x).2.ne'
    have := (c x).2.ne'
    field_simp
  simp only [PositiveTorusBundle.form, LinearMap.compl₁₂_apply, key]

/-- On the once-punctured torus both ends of every arc are the one puncture `v`, so `f*` multiplies
every λ-length by `f(v)²`. -/
theorem edgeStructureHom_torus (f : torusPunctured.punctures → ℝ₊)
    (e : Fin 3) (v : torusPunctured.punctures) :
    T₀.edgeStructureHom f e = f v ^ 2 := by
  have h : ∀ p q : torusPunctured.punctures, p = q := fun p q =>
    Subtype.ext ((Finset.mem_singleton.1 p.2).trans (Finset.mem_singleton.1 q.2).symm)
  simp only [IdealTriangulation.edgeStructureHom, MonoidHom.pi_apply, MonoidHom.mul_apply,
    Pi.evalMonoidHom_apply]
  rw [h (T₀.cornerPuncture _ _) v, h (T₀.cornerPuncture _ _) v, pow_two]

/-- On the once-punctured torus (two faces, side `i` carrying the arc `i`), `α_τ(∂₀, ∂₁) = -2`:
each face contributes `d ln c₁ ∧ d ln c₀ (∂₀, ∂₁) = -1`, the sides being read clockwise. -/
theorem edgeCoordinates_logForm_torus :
    T₀.edgeCoordinates.logForm (Pi.single 0 1) (Pi.single 1 1) = -2 := by
  have hcard : Fintype.card T₀.1.Face = 2 := Fintype.card_fin 2
  norm_num (config := { decide := true }) [IdealTriangulation.edgeCoordinates, Module.Dual.wedge,
    T₀, torusΔ, Fin.sum_univ_three, Pi.single_apply, hcard]

/-- The vertex `vᵢ` of the standard simplex lies in the closure of the open ideal triangle (no
coordinate equal to `1`): it is the limit of `(1 - ε) vᵢ + ε (⅓, ⅓, ⅓)`. -/
theorem vertex_mem_closure (i : Fin 3) :
    (⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩ : stdSimplex ℝ (Fin 3)) ∈
      closure {x : stdSimplex ℝ (Fin 3) | ∀ j, x.1 j ≠ 1} := by
  rw [mem_closure_iff_seq_limit]
  have e : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 2) ∧ 1 / ((n : ℝ) + 2) ≤ 1 / 2 := fun n =>
    ⟨by positivity, by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [n.cast_nonneg (α := ℝ)]⟩
  let m : ℕ → stdSimplex ℝ (Fin 3) := fun n =>
    ⟨fun j => (1 - 1 / ((n : ℝ) + 2)) * (if j = i then 1 else 0) + 1 / ((n : ℝ) + 2) * (1 / 3),
      fun j => by
        obtain ⟨h1, h2⟩ := e n
        show 0 ≤ (1 - 1 / ((n : ℝ) + 2)) * (if j = i then 1 else 0) + 1 / ((n : ℝ) + 2) * (1 / 3)
        split_ifs <;> nlinarith,
      by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
          Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ring⟩
  refine ⟨m, fun n j => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := e n
    show (1 - 1 / ((n : ℝ) + 2)) * (if j = i then 1 else 0) + 1 / ((n : ℝ) + 2) * (1 / 3) ≠ 1
    split_ifs <;> intro h' <;> nlinarith
  · rw [tendsto_subtype_rng]
    refine tendsto_pi_nhds.2 fun j => ?_
    have h0 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (Filter.tendsto_add_atTop_nat 1)
      refine this.congr fun n => ?_
      simp only [Function.comp, Nat.cast_add, Nat.cast_one]; ring
    have := (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul
      (tendsto_const_nhds (x := (if j = i then (1 : ℝ) else 0)))).add
      (h0.mul (tendsto_const_nhds (x := (1 / 3 : ℝ))))
    simp only [sub_zero, one_mul, zero_mul, add_zero] at this
    convert this using 2
    simp only [Pi.single_apply]

/-- The puncture at the corner `vᵢ` of `T` is the limit of the face map at `vᵢ`: if the face map
tends to the puncture `p` at `vᵢ`, then `cornerPuncture T i = p`. -/
theorem cornerPuncture_eq_of_tendsto (τ : S.IdealTriangulation) (T : τ.1.Face) (i : Fin 3)
    (p : S.punctures)
    (h : Filter.Tendsto (fun x => (τ.2.toFun ⟨T, x⟩ : F))
      (Filter.comap Subtype.val (nhds ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩))
      (nhds (p : F))) :
    τ.cornerPuncture T i = p := by
  have := S.t2Space
  have hne : (Filter.comap (Subtype.val : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} → _)
      (nhds ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩)).NeBot :=
    mem_closure_iff_comap_neBot.1 (vertex_mem_closure i)
  have he : ∃ q : S.punctures, Filter.Tendsto (fun x => (τ.2.toFun ⟨T, x⟩ : F))
      (Filter.comap Subtype.val (nhds ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩))
      (nhds (q : F)) :=
    ⟨p, h⟩
  rw [IdealTriangulation.cornerPuncture, dif_pos he]
  exact Subtype.ext (tendsto_nhds_unique he.choose_spec h)

/-- The side chosen by `edgeSide c` carries the edge `c`. -/
theorem edgeSide_spec (τ : S.IdealTriangulation) (c : τ.1.Edge) :
    τ.1.side (τ.edgeSide c).1 (τ.edgeSide c).2 = c := by
  simp only [IdealTriangulation.edgeSide]
  generalize_proofs hne
  exact hne.some.2

/-- `β_τ(∂_{t₁}, ∂_{t₂}) = 1`: `β_τ = ∑ d ln t₁ ∧ d ln t₂`, in this order. -/
theorem triangleCoordinates_logForm_single (τ : S.DecoratedIdealTriangulation)
    (t : τ.triangulation.1.Face) :
    τ.triangleCoordinates.logForm (Pi.single (t, 0) 1) (Pi.single (t, 1) 1) = 1 := by
  simp [triangleCoordinates, Module.Dual.wedge, Pi.single_apply, Finset.sum_ite_eq']

/-- `f(τ)` intertwines the structure groups, `f(τ)(f*c) = [f]* f(τ)(c)`, when every arc `k^t` ends
at the corners `(k+1)_t, (k+2)_t` of `t`. -/
theorem edgeTriangleHom_equivariant (τ : S.DecoratedIdealTriangulation)
    (hend : ∀ (g : S.punctures → ℝ₊) t k, τ.triangulation.edgeStructureHom g (τ.arc t k) =
      g (τ.puncture t (k + 1)) * g (τ.puncture t (k + 2)))
    (g : S.punctures → ℝ₊) (c : τ.triangulation.1.Edge → ℝ₊) :
    τ.edgeTriangleHom (τ.triangulation.edgeStructureHom g * c) =
      τ.triangleStructureHom (QuotientGroup.mk g) * τ.edgeTriangleHom c := by
  funext ⟨t, i⟩
  have := (g (τ.puncture t 0)).2.ne'
  have := (g (τ.puncture t 1)).2.ne'
  have := (g (τ.puncture t 2)).2.ne'
  have := (c (τ.arc t 0)).2.ne'
  have := (c (τ.arc t 1)).2.ne'
  have := (c (τ.arc t 2)).2.ne'
  apply Subtype.ext
  fin_cases i <;>
    simp [edgeTriangleHom, triangleStructureHom, hend, div_eq_mul_inv, Positive.val_mul,
      Positive.coe_inv] <;> field_simp

/-- The puncture `k_t` is read at the corner `v_{c+k}` of `t`, `c` the decoration: if the face map
of `t` tends to the puncture `p` at `v_{c+k}`, then `puncture t k = p`. -/
theorem puncture_eq_of_tendsto (τ : S.DecoratedIdealTriangulation) (t : τ.triangulation.1.Face)
    (k : Fin 3) (p : S.punctures)
    (h : Filter.Tendsto (fun x => (τ.triangulation.2.toFun ⟨t, x⟩ : F))
      (Filter.comap Subtype.val
        (nhds ⟨Pi.single (τ.corner t + k) 1, single_mem_stdSimplex ℝ (τ.corner t + k)⟩))
      (nhds (p : F))) :
    τ.puncture t k = p :=
  cornerPuncture_eq_of_tendsto τ.triangulation t (τ.corner t + k) p h

/-- The classical pentagon: with `T(x, y) = (x • y, x ⋆ y)`, `T₂₃ ∘ T₁₃ ∘ T₁₂ = T₁₂ ∘ T₂₃`. -/
theorem flipPair_pentagon (x y z : ℝ₊ × ℝ₊) :
    let a := flipPair x y; let b := flipPair a.1 z; let d := flipPair a.2 b.2
    let e := flipPair y z; let f := flipPair x e.1
    (b.1, d.1, d.2) = (f.1, f.2, e.2) := by
  obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ := x
  obtain ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ := y
  obtain ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩ := z
  simp only [flipPair, Prod.mk.injEq, Subtype.ext_iff, Positive.val_mul, Positive.coe_add,
    Positive.coe_inv]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> field_simp <;> ring

/-- `T((1, 1), (1, 1)) = ((1, 2), (1/2, 1/2))`. -/
theorem flipPair_one : ((flipPair (1, 1) (1, 1)).1.1 : ℝ) = 1 ∧
    ((flipPair (1, 1) (1, 1)).1.2 : ℝ) = 2 ∧ ((flipPair (1, 1) (1, 1)).2.1 : ℝ) = 1 / 2 ∧
      ((flipPair (1, 1) (1, 1)).2.2 : ℝ) = 1 / 2 := by
  norm_num [flipPair, Positive.val_mul, Positive.coe_add, Positive.coe_inv, Positive.val_one]

/-- After the move, `x'` carries `x • y` and `y'` carries `x ⋆ y`. -/
theorem triangleCoord_elementaryMoveMap {τ τ' : S.DecoratedIdealTriangulation}
    {x y : τ.triangulation.1.Face} {x' y' : τ'.triangulation.1.Face}
    (h : τ.IsDecoratedFlip τ' x y x' y') (c : τ.triangulation.1.Face × Fin 2 → ℝ₊) :
    τ'.triangleCoord x' (τ.elementaryMoveMap h c) =
        (flipPair (τ.triangleCoord x c) (τ.triangleCoord y c)).1 ∧
      τ'.triangleCoord y' (τ.elementaryMoveMap h c) =
        (flipPair (τ.triangleCoord x c) (τ.triangleCoord y c)).2 := by
  have hne : y' ≠ x' := fun e => h.2.1 e.symm
  simp [triangleCoord, elementaryMoveMap, hne]

/-- Every other triangle keeps its pair: for any bijection `σ` of the remaining faces matching their
decorated triangles (there is one, by the move, and only one, `decoratedFace` being injective), the
pair of `σ f` after the move is the pair of `f` before it. -/
theorem triangleCoord_elementaryMoveMap_of_ne {τ τ' : S.DecoratedIdealTriangulation}
    {x y : τ.triangulation.1.Face} {x' y' : τ'.triangulation.1.Face}
    (h : τ.IsDecoratedFlip τ' x y x' y') (σ : {f // f ≠ x ∧ f ≠ y} ≃ {f // f ≠ x' ∧ f ≠ y'})
    (hσ : ∀ f, τ'.decoratedFace (σ f) = τ.decoratedFace f)
    (c : τ.triangulation.1.Face × Fin 2 → ℝ₊) (f : {f // f ≠ x ∧ f ≠ y}) :
    τ'.triangleCoord (σ f) (τ.elementaryMoveMap h c) = τ.triangleCoord f c := by
  have key : (h.2.2.2.2.2.2.2.2.2.1.choose.symm (σ f)).1 = f.1 :=
    SkeinTeichmullerDecoratedSanity.decoratedFace_injective τ (by
      rw [← h.2.2.2.2.2.2.2.2.2.1.choose_spec, Equiv.apply_symm_apply, hσ])
  simp only [triangleCoord, elementaryMoveMap, dif_pos (σ f).2, key]

/-- Three changes of decoration in `t` give back the coordinates: `S(τ_t · τ)` has order three. -/
theorem decorationChangeMap_three (τ : S.DecoratedIdealTriangulation)
    (t : τ.triangulation.1.Face) (c : τ.triangulation.1.Face × Fin 2 → ℝ₊) :
    (τ.decorationChangeMap t)^[3] c = c := by
  funext ⟨s, i⟩
  by_cases hs : s = t
  · subst hs
    apply Subtype.ext
    fin_cases i <;>
      simp [Function.iterate_succ_apply', decorationChangeMap, triangleCoord, div_eq_mul_inv]
  · simp [Function.iterate_succ_apply', decorationChangeMap, hs]

/-- `S(τ_t · τ) ∘ f(τ) = f(τ_t)` on `t`: with `k^{t'} = (k+1)^t`, the pair of `t` becomes
`(0^t / 2^t, 1^t / 2^t)`. -/
theorem decorationChangeMap_edgeTriangleHom (τ : S.DecoratedIdealTriangulation)
    (t : τ.triangulation.1.Face) (c : τ.triangulation.1.Edge → ℝ₊) :
    τ.decorationChangeMap t (τ.edgeTriangleHom c) (t, 0) = c (τ.arc t 0) / c (τ.arc t 2) ∧
      τ.decorationChangeMap t (τ.edgeTriangleHom c) (t, 1) = c (τ.arc t 1) / c (τ.arc t 2) := by
  constructor <;> apply Subtype.ext <;>
    simp [decorationChangeMap, triangleCoord, edgeTriangleHom, div_eq_mul_inv, Positive.val_mul,
      Positive.coe_inv]

/-- The source values: `u = 1/t₁` on `(1^t, 2^t)`, `t₂` on `(0^t, 1^t)`, `t₂/t₁` on `(0^t, 2^t)`. -/
theorem pathWeight_source (τ : S.DecoratedIdealTriangulation)
    (c : τ.triangulation.1.Face × Fin 2 → ℝ₊) (t : τ.triangulation.1.Face) :
    τ.pathWeight c t 1 2 = (c (t, 0))⁻¹ ∧ τ.pathWeight c t 0 1 = c (t, 1) ∧
      τ.pathWeight c t 0 2 = c (t, 1) / c (t, 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Subtype.ext <;>
    simp [pathWeight, triangleCoord, div_eq_mul_inv, Positive.val_mul, Positive.coe_inv]

/-- `u(γ⁻¹) = u(γ)⁻¹`, and a path returning to its arc has weight `1`. -/
theorem pathWeight_swap (τ : S.DecoratedIdealTriangulation)
    (c : τ.triangulation.1.Face × Fin 2 → ℝ₊) (t : τ.triangulation.1.Face) (a b : Fin 3) :
    τ.pathWeight c t b a = (τ.pathWeight c t a b)⁻¹ ∧ τ.pathWeight c t a a = 1 := by
  simp [pathWeight]

/-- The weight is multiplicative in the point of `S(τ)`. -/
theorem pathWeight_mul (τ : S.DecoratedIdealTriangulation)
    (c d : τ.triangulation.1.Face × Fin 2 → ℝ₊) (t : τ.triangulation.1.Face) (a b : Fin 3) :
    τ.pathWeight (c * d) t a b = τ.pathWeight c t a b * τ.pathWeight d t a b := by
  have hv : ∀ k : Fin 3, ![1, (c * d) (t, 1), (c * d) (t, 1) / (c * d) (t, 0)] k =
      ![1, c (t, 1), c (t, 1) / c (t, 0)] k * ![1, d (t, 1), d (t, 1) / d (t, 0)] k := by
    intro k; fin_cases k <;> simp [mul_div_mul_comm]
  simp only [pathWeight, triangleCoord, hv, mul_div_mul_comm]

/-- `μ_τ` is a group homomorphism: `μ_τ(c d) = μ_τ(c) + μ_τ(d)` on every loop. -/
theorem momentumMap_mul (τ : S.DecoratedIdealTriangulation)
    (c d : τ.triangulation.1.Face × Fin 2 → ℝ₊) (γ : τ.TriangleLoop) :
    τ.momentumMap (c * d) γ = τ.momentumMap c γ + τ.momentumMap d γ := by
  simp only [momentumMap, pathWeight_mul, Positive.val_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    Real.log_mul (τ.pathWeight c (γ.seg i).1 (γ.seg i).2.1 (γ.seg i).2.2).2.ne'
      (τ.pathWeight d (γ.seg i).1 (γ.seg i).2.1 (γ.seg i).2.2).2.ne'

/-- At the unit of `S(τ)` every weight is `1` and the momentum vanishes on every loop. -/
theorem momentumMap_one (τ : S.DecoratedIdealTriangulation) (γ : τ.TriangleLoop) :
    τ.momentumMap 1 γ = 0 := by
  have h1 : ∀ t a b, τ.pathWeight 1 t a b = 1 := by
    intro t a b; fin_cases a <;> fin_cases b <;> simp [pathWeight, triangleCoord]
  simp [momentumMap, h1]

/-- `ξ` is injective on `P ℝ₊^V`: `ξ_f = 0` only for constant `f`. -/
theorem punctureLoopHom_injective : Function.Injective S.punctureLoopHom := by
  refine (injective_iff_map_eq_one _).2 fun a ha => ?_
  induction a using QuotientGroup.induction_on with
  | H f =>
    have h1 : (Submodule.Quotient.mk (fun v => Real.log (f v)) :
        (S.punctures → ℝ) ⧸ Submodule.span ℝ {(1 : S.punctures → ℝ)}) = 0 := by
      simpa [PuncturedSurface.punctureLoopHom] using ha
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 h1)
    refine (QuotientGroup.eq_one_iff f).2 ⟨⟨Real.exp r, Real.exp_pos r⟩, funext fun v => ?_⟩
    have hv := congrFun hr v
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hv
    apply Subtype.ext
    show Real.exp r = _
    rw [hv, Real.exp_log (f v).2]

/-- `ξ` inverts `exp`: `ξ_{exp ∘ h}` is the class of `∑_v h(v) γ_v`. -/
theorem punctureLoopHom_exp (h : S.punctures → ℝ) :
    S.punctureLoopHom (QuotientGroup.mk fun v => ⟨Real.exp (h v), Real.exp_pos _⟩) =
      Multiplicative.ofAdd (Submodule.Quotient.mk h) := by
  simp [PuncturedSurface.punctureLoopHom]

/-- `R(τ)` on the once-punctured torus: the principal `ℝ₊^V`-bundle `ℝ₊^{Fin 3}` of λ-lengths of
the three arcs of the two-triangle ideal triangulation, with Kashaev's form `α_τ`. -/
def edgeCoordinates_torus : PositiveTorusBundle torusΔ.Edge (torusPunctured.punctures → ℝ₊) :=
  T₀.edgeCoordinates

/-- The decorated ideal triangulation `τ₀` of the once-punctured torus: the ideal triangulation
`T₀`, each face decorated at `v₀`. -/
abbrev τ₀ : torusPunctured.DecoratedIdealTriangulation := ⟨T₀, fun _ => 0⟩

/-- A loop in normal position on the decorated once-punctured torus: from `0^t` to `1^t` in face
`0`, out through edge `2` into face `1`, from `1^t` to `0^t` there, back through edge `1`; an
essential simple closed curve. -/
def triangleLoop_torus : τ₀.TriangleLoop where
  length := 1
  seg := ![(0, 0, 1), (1, 1, 0)]
  ne i := by fin_cases i <;> decide
  glued i := by fin_cases i <;> decide

/-- `μ_τ` on the torus loop: `u = t₂` of face `0` on `(0^t, 1^t)` and `u = 1/t₂` of face `1` on
`(1^t, 0^t)`, so `⟨μ_τ(c), γ⟩ = ln t₂(0) - ln t₂(1)`. -/
theorem momentumMap_triangleLoop_torus (c : τ₀.triangulation.1.Face × Fin 2 → ℝ₊) :
    τ₀.momentumMap c triangleLoop_torus = Real.log (c (0, 1)) - Real.log (c (1, 1)) := by
  change ∑ i : Fin 2, Real.log (τ₀.pathWeight c (![(0, 0, 1), (1, 1, 0)] i).1
    (![(0, 0, 1), (1, 1, 0)] i).2.1 (![(0, 0, 1), (1, 1, 0)] i).2.2 : ℝ) = _
  simp only [pathWeight, triangleCoord, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, div_one, Matrix.cons_val_fin_one, one_div, Positive.coe_inv, Real.log_inv,
    sub_eq_add_neg]

/-- The base of `R(τ)` on the once-punctured torus is not a point: the class of the λ-lengths
`(2, 1, 1)` is not the unit, `f*` rescaling all three arcs by the same `f(v)²` (rules out the
one-point type).
Catalogue: qt-con-the-principal-bundle-r-tau-of-edge-coordinates. -/
theorem base_torus_ne_one :
    (QuotientGroup.mk (fun e : Fin 3 => if e = 0 then (⟨2, two_pos⟩ : ℝ₊) else 1) :
      T₀.edgeCoordinates.Base) ≠ 1 := by
  intro h
  obtain ⟨f, hf⟩ := MonoidHom.mem_range.1 ((QuotientGroup.eq_one_iff _).1 h)
  obtain ⟨v, hv⟩ : torusPunctured.punctures.Nonempty := Finset.singleton_nonempty _
  change T₀.edgeStructureHom f = _ at hf
  have h0 := congrFun hf 0
  have h1 := congrFun hf 1
  rw [edgeStructureHom_torus f 0 ⟨v, hv⟩] at h0
  rw [edgeStructureHom_torus f 1 ⟨v, hv⟩] at h1
  have h2 := congrArg Subtype.val (h0.symm.trans h1)
  norm_num at h2

/-- The 2-form of `R(τ)` on the torus at the point `c = (2, 1, 1)`: `α_τ(∂₀, ∂₁) = -2` read on
`(∂₀ / c₀, ∂₁ / c₁) = (½ ∂₀, ∂₁)` gives `-1` (rules out the zero form, and the form `α_τ` that
ignores the base point, which gives `-2`).
Catalogue: qt-con-the-principal-bundle-r-tau-of-edge-coordinates. -/
theorem form_torus :
    T₀.edgeCoordinates.form (fun e : Fin 3 => if e = 0 then (⟨2, two_pos⟩ : ℝ₊) else 1)
      (Pi.single 0 1) (Pi.single 1 1) = -1 := by
  have hcard : Fintype.card T₀.1.Face = 2 := Fintype.card_fin 2
  norm_num (config := { decide := true }) [PositiveTorusBundle.form,
    IdealTriangulation.edgeCoordinates, Module.Dual.wedge, T₀, torusΔ, Fin.sum_univ_three,
    Pi.single_apply, hcard]

end CoordinateSanity
