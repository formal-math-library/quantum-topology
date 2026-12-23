/-
Tests for ordered gluings of tetrahedra.
-/
import Canon.Topology.Triangulation.OrderedGluing
import Canon.Topology.PiecewiseLinear.Pachner
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Constructions

/-!
# Tests for ordered gluings

The double of a tetrahedron is an ordered gluing: boundary points of the two tetrahedra are
identified at the same barycentric coordinates, interior points are kept apart, and the glued
space is compact. A pairing of one triangle with itself is excluded, so no triangle
stays free; two triangles of one tetrahedron may be paired. An ordered gluing is an
ordered gluing of tetrahedra by permutations of the labels, with the same glued space, and every
orientable ordered gluing by permutations comes from one. The faces of an ordered gluing cancel
in pairs in a signed sum of its tetrahedra, and conversely such a pairing of faces is a gluing;
so two triangles of one tetrahedron are paired only if their numbers differ in parity. The
figure-eight knot complement is glued from two tetrahedra.
-/

namespace OrderedGluingSanity

open OrderedGluing

/-- The double of a tetrahedron: two tetrahedra, each triangle glued to the corresponding one. -/
def double : OrderedGluing where
  numTet := 2
  partner a := (1 - a.1, a.2)
  partner_partner := by decide
  partner_ne := by decide

/-- The figure-eight knot complement, without its cusp neighbourhood: two tetrahedra, the triangle
`i` of one glued to the triangle `i + 2` of the other. -/
def figureEight : OrderedGluing where
  numTet := 2
  partner a := (1 - a.1, a.2 + 2)
  partner_partner := by decide
  partner_ne := by decide

/-- The figure-eight gluing has one vertex. -/
theorem toSpace_vertex_figureEight (t : Fin figureEight.numTet) (a : Fin 4) :
    figureEight.toSpace t (stdSimplex.vertex a) =
      figureEight.toSpace (0 : Fin 2) (stdSimplex.vertex 0) := by
  have step : ∀ (t : Fin 2) (i : Fin 4) (k : Fin 3),
      figureEight.toSpace t (stdSimplex.vertex (i.succAbove k)) =
        figureEight.toSpace (1 - t : Fin 2) (stdSimplex.vertex ((i + 2).succAbove k)) :=
    fun t i k => Quot.sound ⟨i, by simp, rfl, fun l => by simp [Pi.single_apply, figureEight]⟩
  revert t
  show ∀ t : Fin 2, _
  intro t
  fin_cases t <;> fin_cases a
  · rfl
  · exact (step 0 0 0).trans (step 1 1 0)
  · exact (step 0 0 1).trans (step 1 0 0)
  · exact (step 0 0 2).trans ((step 1 1 2).trans ((step 0 0 1).trans (step 1 0 0)))
  · exact step 1 1 0
  · exact step 1 0 0
  · exact (step 1 0 1).trans ((step 0 0 0).trans (step 1 1 0))
  · exact (step 1 1 2).trans ((step 0 0 1).trans (step 1 0 0))

/-- Two tetrahedra whose triangles opposite to the same vertex are paired are mirror images along
this triangle: its points are identified at the same coordinates. -/
theorem toSpace_eq_of_partner_eq (K : OrderedGluing) (t s : Fin K.numTet) (i : Fin 4)
    (h : K.partner (t, i) = (s, i)) (x : stdSimplex ℝ (Fin 4)) (hx : x.1 i = 0) :
    K.toSpace t x = K.toSpace s x :=
  Quot.sound ⟨i, hx, by rw [h], fun _ => by rw [h]⟩

/-- Points of the boundary of the double are identified at the same coordinates. -/
theorem toSpace_boundary (x : stdSimplex ℝ (Fin 4)) (i : Fin 4) (h : x.1 i = 0) :
    double.toSpace (0 : Fin 2) x = double.toSpace (1 : Fin 2) x :=
  toSpace_eq_of_partner_eq double _ _ i rfl x h

/-- The glued points have the same coordinates at the vertices in their order. -/
theorem glueStep_coord (K : OrderedGluing) (a b : Fin K.numTet × stdSimplex ℝ (Fin 4))
    (h : K.GlueStep a b) :
    ∃ i j : Fin 4, a.2.1 i = 0 ∧ b.2.1 j = 0 ∧
      ∀ k : Fin 3, b.2.1 (j.succAbove k) = a.2.1 (i.succAbove k) := by
  obtain ⟨i, hi, -, hj⟩ := h
  refine ⟨i, _, hi, ?_, hj⟩
  have ha := a.2.2.2
  have hb := b.2.2.2
  rw [Fin.sum_univ_succAbove _ i] at ha
  rw [Fin.sum_univ_succAbove _ (K.partner (a.1, i)).2] at hb
  simp only [hj] at hb
  linarith

/-- The open tetrahedra are embedded and disjoint: a point inside a tetrahedron is identified with
no other point. -/
theorem eq_of_toSpace_eq_of_interior (K : OrderedGluing) (t s : Fin K.numTet)
    (x y : stdSimplex ℝ (Fin 4)) (hx : ∀ i, x.1 i ≠ 0) (h : K.toSpace t x = K.toSpace s y) :
    t = s ∧ x = y := by
  have hf : ∀ a b, K.GlueStep a b → ((t, x) = a) = ((t, x) = b) := by
    intro a b hab
    obtain ⟨i, j, hi, hj, -⟩ := glueStep_coord K a b hab
    exact propext ⟨fun e => absurd hi (e ▸ hx i), fun e => absurd hj (e ▸ hx j)⟩
  have e : ((t, x) = (t, x)) = ((t, x) = (s, y)) :=
    congrArg (Quot.lift (fun a => (t, x) = a) hf) h
  exact Prod.ext_iff.1 (e.mp rfl)

/-- Interior points of the two tetrahedra of the double are different points. -/
theorem toSpace_interior_ne (x y : stdSimplex ℝ (Fin 4)) (hx : ∀ i, x.1 i ≠ 0) :
    double.toSpace (0 : Fin 2) x ≠ double.toSpace (1 : Fin 2) y := fun h =>
  Fin.zero_ne_one (eq_of_toSpace_eq_of_interior double _ _ x y hx h).1

/-- Two triangles of one tetrahedron may be paired. -/
theorem exists_paired_within : ∃ (K : OrderedGluing) (a : Fin K.numTet × Fin 4),
    (K.partner a).1 = a.1 :=
  ⟨⟨1, fun a => (a.1, Fin.rev a.2), by decide, by decide, by decide⟩,
    (⟨0, one_pos⟩, 0), rfl⟩

/-- Triangles of one tetrahedron are paired only if their numbers differ in parity, so that their
signs in the boundary are opposite. -/
theorem parity_of_paired_within (K : OrderedGluing) (t : Fin K.numTet) (i j : Fin 4)
    (h : K.partner (t, i) = (t, j)) : ((i : ℕ) + j) % 2 = 1 := by
  obtain ⟨ε, hf⟩ := K.orientable
  have e := hf (t, i)
  rw [h] at e
  exact (by decide : ∀ (u : ℤˣ) (i j : Fin 4), u * (-1) ^ (j : ℕ) = -(u * (-1) ^ (i : ℕ)) →
    ((i : ℕ) + j) % 2 = 1) (ε t) i j e

/-- Gluing `0` to `2` and `1` to `3` in one tetrahedron is no ordered gluing. -/
theorem not_exists_even_pairing :
    ¬ ∃ (K : OrderedGluing) (t : Fin K.numTet), K.partner (t, 0) = (t, 2) :=
  fun ⟨K, t, h⟩ => by simpa using parity_of_paired_within K t 0 2 h

/-- An ordered gluing is a pairing of the triangles under which the faces of some signed sum of
the tetrahedra cancel: whatever value each pair of triangles is given, the signed values of all
triangles add up to `0`. -/
theorem exists_gluing_iff_cancel (n : ℕ) (P : Fin n × Fin 4 → Fin n × Fin 4)
    (hP : ∀ a, P (P a) = a) (hne : ∀ a, P a ≠ a) :
    (∃ ε : Fin n → ℤ, (∀ t, ε t = 1 ∨ ε t = -1) ∧ ∀ w : Fin n × Fin 4 → ℤ,
        (∀ a, w (P a) = w a) → ∑ a, ε a.1 * (-1) ^ (a.2 : ℕ) * w a = 0) ↔
      ∃ K : OrderedGluing,
        (⟨K.numTet, K.partner⟩ : Σ m, Fin m × Fin 4 → Fin m × Fin 4) = ⟨n, P⟩ := by
  constructor
  · rintro ⟨ε, hε, h⟩
    refine ⟨⟨n, P, hP, hne, fun t => if ε t = 1 then 1 else -1, fun f => Units.ext ?_⟩, rfl⟩
    have hval : ∀ t, ((if ε t = 1 then (1 : ℤˣ) else -1 : ℤˣ) : ℤ) = ε t := fun t => by
      rcases hε t with e | e <;> simp [e]
    push_cast [Units.val_neg, hval]
    have hw := h (fun a => if a = f ∨ a = P f then 1 else 0) fun a => by
      have e₁ : P a = f ↔ a = P f := ⟨fun e => e ▸ (hP a).symm, fun e => e ▸ hP f⟩
      have e₂ : P a = P f ↔ a = f := ⟨fun e => by rw [← hP a, e, hP], fun e => by rw [e]⟩
      simp only [e₁, e₂, or_comm]
    simp only [mul_ite, mul_one, mul_zero] at hw
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero,
      show (Finset.univ.filter fun a => a = f ∨ a = P f) = {f, P f} by ext; simp,
      Finset.sum_pair (hne f).symm] at hw
    linarith
  · rintro ⟨⟨m, Q, hQ, hQne, ε, hf⟩, hK⟩
    cases hK
    refine ⟨fun t => ε t, fun t => (Int.units_eq_one_or (ε t)).imp
      (fun e => by simp [e]) (fun e => by simp [e]), fun w hw => Finset.sum_involution (fun a _ => Q a) (fun a _ => ?_)
      (fun a _ _ => hQne a) (fun _ _ => Finset.mem_univ _) (fun a _ => hQ a)⟩
    have e := congrArg (Units.val : ℤˣ → ℤ) (hf a)
    push_cast at e
    rw [hw a, e]
    ring

/-- A glued space is compact. -/
theorem compactSpace (K : OrderedGluing) : CompactSpace K.Space := by
  have : CompactSpace (stdSimplex ℝ (Fin 4)) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin 4))
  exact inferInstanceAs (CompactSpace (Quot K.GlueStep))

/-- A set of the glued space is open exactly when it is open in each tetrahedron. -/
theorem isOpen_space_iff (K : OrderedGluing) (U : Set K.Space) :
    IsOpen U ↔ ∀ t, IsOpen (K.toSpace t ⁻¹' U) := by
  have h : IsOpen U ↔ IsOpen (Quot.mk K.GlueStep ⁻¹' U) := Iff.rfl
  rw [h]
  refine ⟨fun hU t => hU.preimage (continuous_const.prodMk continuous_id), fun hU => ?_⟩
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨t, x⟩ hx
  exact ⟨{t} ×ˢ (K.toSpace t ⁻¹' U), fun ⟨t', y⟩ ⟨ht, hy⟩ => by cases ht; exact hy,
    (isOpen_discrete _).prod (hU t), ⟨rfl, hx⟩⟩

/-- A gluing with at least one tetrahedron is not the pairing of each triangle with itself. -/
theorem not_self_glued (K : OrderedGluing) (h0 : 0 < K.numTet) : K.partner ≠ id :=
  fun h => K.partner_ne (⟨0, h0⟩, 0) (congrFun h _)

/-- A glued space has no free triangles: a point inside a triangle is identified with a second
point of the tetrahedra. -/
theorem exists_ne_toSpace_eq (K : OrderedGluing) (t : Fin K.numTet) (x : stdSimplex ℝ (Fin 4))
    (i : Fin 4) (h : x.1 i = 0) (hne : ∀ j, j ≠ i → x.1 j ≠ 0) :
    ∃ b : Fin K.numTet × stdSimplex ℝ (Fin 4),
      b ≠ (t, x) ∧ K.toSpace b.1 b.2 = K.toSpace t x := by
  have hsum : ∑ k : Fin 3, x.1 (i.succAbove k) = 1 := by
    have hx := x.2.2
    rwa [Fin.sum_univ_succAbove _ i, h, zero_add] at hx
  set j := (K.partner (t, i)).2 with hj
  let y : stdSimplex ℝ (Fin 4) := ⟨Fin.insertNth j 0 fun k => x.1 (i.succAbove k),
    fun l => Fin.succAboveCases j (by simp) (fun k => by simpa using x.2.1 _) l,
    by rw [Fin.sum_univ_succAbove _ j]; simpa using hsum⟩
  refine ⟨((K.partner (t, i)).1, y), fun e => ?_,
    (Quot.sound ⟨i, h, rfl, fun k => by simp [y, ← hj]⟩).symm⟩
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
  have hji : j = i := by
    by_contra hn
    apply hne j hn
    rw [show x = y from e₂.symm]
    simp [y]
  exact K.partner_ne (t, i) (Prod.ext e₁ hji)

/-- The gluing is symmetric: it does not matter from which side a triangle is read. -/
theorem glueStep_symm (K : OrderedGluing) {a b : Fin K.numTet × stdSimplex ℝ (Fin 4)}
    (h : K.GlueStep a b) : K.GlueStep b a := by
  obtain ⟨i, hi, hb, hj⟩ := h
  have hp : (b.1, (K.partner (a.1, i)).2) = K.partner (a.1, i) := by rw [hb]
  refine ⟨(K.partner (a.1, i)).2, ?_, ?_, ?_⟩
  · have ha' := a.2.2.2
    have hb' := b.2.2.2
    rw [Fin.sum_univ_succAbove _ i] at ha'
    rw [Fin.sum_univ_succAbove _ (K.partner (a.1, i)).2] at hb'
    simp only [hj] at hb'
    linarith
  · rw [hp, K.partner_partner]
  · intro j
    rw [hp, K.partner_partner]
    exact (hj j).symm

/-- An ordered gluing as a gluing by permutations of the labels. -/
def toTetrahedralGluing (K : OrderedGluing) : TetrahedralGluing (Fin K.numTet) where
  partner := K.partner
  vertexMap f := (finSuccEquiv' f.2).trans (finSuccEquiv' (K.partner f).2).symm
  partner_partner := K.partner_partner
  partner_ne := K.partner_ne
  vertexMap_self f := by simp
  vertexMap_partner f := by rw [K.partner_partner]; rfl

theorem vertexMap_succAbove (K : OrderedGluing) (f : Fin K.numTet × Fin 4) (k : Fin 3) :
    (toTetrahedralGluing K).vertexMap f (f.2.succAbove k) = (K.partner f).2.succAbove k := by
  simp [toTetrahedralGluing]

/-- Gluing by permutations is ordered, and makes the same identifications. -/
theorem toTetrahedralGluing_spec (K : OrderedGluing) :
    (toTetrahedralGluing K).IsOrdered ∧
      ∀ a b : Fin K.numTet × stdSimplex ℝ (Fin 4),
        K.GlueStep a b ↔ (toTetrahedralGluing K).Glued ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ := by
  refine ⟨fun f b c hb hc hbc => ?_, fun a b => ⟨?_, ?_⟩⟩
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hb
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hc
    rw [vertexMap_succAbove, vertexMap_succAbove]
    exact Fin.strictMono_succAbove _ (Fin.succAbove_lt_succAbove_iff.1 hbc)
  · intro h
    obtain ⟨i, hi, hb, hk⟩ := h
    refine ⟨i, hi, hb.symm, fun c => ?_⟩
    rcases eq_or_ne c i with rfl | hc
    · rw [show (toTetrahedralGluing K).vertexMap (a.1, c) c = (K.partner (a.1, c)).2 from
        (toTetrahedralGluing K).vertexMap_self (a.1, c)]
      have ha' := a.2.2.2
      have hb' := b.2.2.2
      rw [Fin.sum_univ_succAbove _ c] at ha'
      rw [Fin.sum_univ_succAbove _ (K.partner (a.1, c)).2] at hb'
      simp only [hk] at hb'
      show b.2.1 _ = a.2.1 c
      linarith
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hc
      rw [vertexMap_succAbove K (a.1, i)]
      exact hk k
  · rintro ⟨i, hi, hb, hc⟩
    refine ⟨i, hi, hb.symm, fun k => ?_⟩
    rw [← vertexMap_succAbove K (a.1, i)]
    exact hc _

/-- The glued space is that of the gluing by permutations. -/
theorem nonempty_space_homeomorph (K : OrderedGluing) :
    Nonempty (K.Space ≃ₜ (toTetrahedralGluing K).space) := by
  have h := (toTetrahedralGluing_spec K).2
  refine ⟨{
    toFun := Quot.lift (fun a => Quot.mk _ ⟨a.1, a.2⟩) fun a b hab => Quot.sound ((h a b).1 hab)
    invFun := Quot.lift (fun x => Quot.mk _ (x.1, x.2)) fun x y hxy =>
      Quot.sound ((h (x.1, x.2) (y.1, y.2)).2 hxy)
    left_inv := by rintro ⟨a⟩; rfl
    right_inv := by rintro ⟨x⟩; rfl
    continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp ?_)
    continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp ?_) }⟩
  · exact continuous_prod_of_discrete_left.2 fun t =>
      continuous_sigmaMk (σ := fun _ : Fin K.numTet => stdSimplex ℝ (Fin 4)) (i := t)
  · exact continuous_sigma fun t => continuous_const.prodMk continuous_id

/-- A gluing by permutations that is ordered and orientable comes from an ordered gluing. -/
theorem eq_toTetrahedralGluing {n : ℕ} (g : TetrahedralGluing (Fin n)) (hg : g.IsOrdered)
    (hor : ∃ ε : Fin n → ℤˣ, ∀ f, ε (g.partner f).1 *
      (-1) ^ ((g.partner f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    (f : Fin n × Fin 4) :
    g.vertexMap f =
      (toTetrahedralGluing ⟨n, g.partner, g.partner_partner, g.partner_ne, hor⟩).vertexMap f := by
  let K : OrderedGluing := ⟨n, g.partner, g.partner_partner, g.partner_ne, hor⟩
  have hne : ∀ k, g.vertexMap f (f.2.succAbove k) ≠ (g.partner f).2 := fun k h =>
    Fin.succAbove_ne f.2 k ((g.vertexMap f).injective (h.trans (g.vertexMap_self f).symm))
  choose e he using fun k => Fin.exists_succAbove_eq (hne k)
  have hmono : StrictMono e := fun k l hkl => Fin.succAbove_lt_succAbove_iff.1 <| by
    rw [he, he]
    exact hg f _ _ (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _)
      (Fin.strictMono_succAbove _ hkl)
  have hid : e = id := StrictMono.eq_id hmono
  refine Equiv.ext fun c => ?_
  rcases eq_or_ne c f.2 with rfl | hc
  · rw [g.vertexMap_self, (toTetrahedralGluing K).vertexMap_self]
    rfl
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hc
    rw [vertexMap_succAbove, ← he k, hid]
    rfl

end OrderedGluingSanity
