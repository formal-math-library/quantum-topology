/-
Tests for group-valued 1-cocycles and their covering complexes.
-/
import Canon.AlgebraicTopology.TQFT.DijkgraafWitten.Lattice.Sanity
import Canon.Lemmas.Links2.SimplicialCohomology.DegreeOne
import Canon.Lemmas.FurtherNotions.SimplicialCocycle
import Canon.Published2.SimplicialCocycle

/-!
# Tests for 1-cocycles and coverings

Cocycles: the form with ordered simplices, the filled and the hollow triangle.
Coboundaries: the three edges of a triangle, a path, the projective plane; with coefficients in an
abelian group all cocycles are coboundaries when the first simplicial cohomology is zero.
Coverings: unique lifting of simplices, which makes the projection a covering; the number of lifts;
sections and coboundaries; deck transformations; the trivial covering; the double covering of a
circle by a hexagon.
-/

namespace Published2.SimplicialCocycleSanity

open DijkgraafWittenLatticeSanity

variable {ι : Type*} [DecidableEq ι] {K : AbstractSimplicialComplex ι} {G : Type*} [Group G]

/-- Property. For ordered vertices a cocycle is the same as a function `σ` on the edges `i < j`
with `σ i k = σ i j * σ j k` for the triangles `i < j < k`. -/
theorem existsUnique_of_lt {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    (σ : ι → ι → G)
    (hσ : ∀ i j k, i < j → j < k → ({i, j, k} : Finset ι) ∈ K → σ i k = σ i j * σ j k) :
    ∃! c : SimplicialCocycle K G, ∀ i j, i < j → ({i, j} : Finset ι) ∈ K → c i j = σ i j :=
  SimplicialCocycle.existsUnique_iff_of_lt.2 fun i j k hij hjk hK => (hσ i j k hij hjk hK).symm

/-- Example. A function on the vertices has a coboundary, which is a cocycle. -/
theorem exists_coboundary (h : ι → G) :
    ∃ c : SimplicialCocycle K G, ∀ i j, ({i, j} : Finset ι) ∈ K → c i j = h i * (h j)⁻¹ :=
  ⟨⟨_, isFlat_gaugeTransform_one h⟩, fun i j hK =>
    (if_pos hK).trans (congrArg (· * (h j)⁻¹) (mul_one (h i)))⟩

/-- Non-example. On a filled triangle the labels of the three edges, read around the triangle,
multiply to the unit, so that they are not `-1`, `1` and `1`. -/
theorem fullTriangle (c : SimplicialCocycle (⊤ : AbstractSimplicialComplex (Fin 3)) ℤˣ) :
    c 0 1 * c 1 2 * c 2 0 = 1 :=
  c.isFlat 0 1 2 (Finset.insert_nonempty _ _)

/-- Example. On the hollow triangle they can be. -/
theorem hollowTriangle_neg_one :
    ∃ c : SimplicialCocycle hollowTriangle ℤˣ, c 0 1 = -1 ∧ c 1 2 = 1 ∧ c 2 0 = 1 :=
  ⟨⟨hollowField, isFlat_hollowField⟩, by decide, by decide, by decide⟩

/-- Property. A cocycle is a coboundary exactly when its covering has a section, which carries
simplices to simplices. -/
theorem isCoboundary_iff_exists_section [DecidableEq G] (c : SimplicialCocycle K G) :
    c.IsCoboundary ↔ ∃ φ : ι → G, ∀ s ∈ K, s.image (fun i => (φ i, i)) ∈ c.cover := by
  refine exists_congr fun φ => ⟨fun h s hs => ⟨?_, fun x hx y hy => ?_⟩, fun h i j hK => ?_⟩
  · rw [Finset.image_image]
    exact (Finset.image_id (s := s)).symm ▸ hs
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
    have hK : {i, j} ∈ K := (K.isRelLowerSet_faces hs).2
      (Finset.insert_subset hi (Finset.singleton_subset_iff.2 hj)) (Finset.insert_nonempty _ _)
    exact eq_mul_of_inv_mul_eq (h i j hK).symm
  · have hi := Finset.mem_image_of_mem (fun i => (φ i, i)) (Finset.mem_insert_self i {j})
    have hj := Finset.mem_image_of_mem (fun i => (φ i, i))
      (Finset.mem_insert_of_mem (a := j) (b := i) (Finset.mem_singleton_self j))
    exact eq_inv_mul_of_mul_eq ((h _ hK).2 _ hi _ hj).symm

/-- Property. On a filled triangle every cocycle is a coboundary, also for a group that is not
abelian. -/
theorem isCoboundary_fullTriangle
    (c : SimplicialCocycle (⊤ : AbstractSimplicialComplex (Fin 3)) (Equiv.Perm (Fin 3))) :
    c.IsCoboundary :=
  ⟨c 0, fun i j _ => eq_inv_mul_of_mul_eq (c.mul_apply (s := Finset.univ) Finset.univ_nonempty
    (Finset.mem_univ 0) (Finset.mem_univ i) (Finset.mem_univ j))⟩

/-- For ordered vertices only the increasing edges matter for a coboundary. -/
theorem isCoboundary_of_lt {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    {c : SimplicialCocycle K G} (φ : ι → G)
    (h : ∀ i j, i < j → {i, j} ∈ K → c i j = (φ i)⁻¹ * φ j) : c.IsCoboundary := by
  refine ⟨φ, fun i j hK => ?_⟩
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact h i j hij hK
  · exact (c.map_self i).trans (inv_mul_cancel (φ i)).symm
  · rw [c.map_swap j i, h j i hij (Finset.pair_comm i j ▸ hK), mul_inv_rev, inv_inv]

/-- Property. On the hollow triangle a cocycle is a coboundary exactly when the labels multiply to
the unit around the triangle. -/
theorem isCoboundary_hollowTriangle_iff (c : SimplicialCocycle hollowTriangle G) :
    c.IsCoboundary ↔ c 0 1 * c 1 2 * c 2 0 = 1 := by
  constructor
  · rintro ⟨φ, h⟩
    have hK (i j : Fin 3) : {i, j} ∈ hollowTriangle :=
      ⟨Finset.insert_nonempty _ _, Finset.card_le_two⟩
    rw [h 0 1 (hK 0 1), h 1 2 (hK 1 2), h 2 0 (hK 2 0)]
    group
  · intro h
    have h02 : c 0 1 * c 1 2 = c 0 2 := (mul_eq_one_iff_eq_inv.1 h).trans (c.map_swap 2 0).symm
    have h00 : c 0 0 = 1 := c.map_self 0
    refine isCoboundary_of_lt (c 0) fun i j hij _ => ?_
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    · rw [h00, inv_one, one_mul]
    · rw [h00, inv_one, one_mul]
    · rw [← h02, inv_mul_cancel_left]

/-- Property. On a path of two edges every cocycle is a coboundary. -/
theorem isCoboundary_path {K : AbstractSimplicialComplex (Fin 3)} (hK : {0, 2} ∉ K)
    (c : SimplicialCocycle K ℤˣ) : c.IsCoboundary := by
  refine isCoboundary_of_lt ![1, c 0 1, c 0 1 * c 1 2] fun i j hij h => ?_
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
    (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  · exact (one_mul (c 0 1)).symm.trans (congrArg (· * c 0 1) inv_one.symm)
  · exact absurd h hK
  · exact (inv_mul_cancel_left (c 0 1) (c 1 2)).symm

/-- The ten triangles of the projective plane with six vertices. -/
def projectiveTriangles : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {0, 1, 5}, {1, 2, 4}, {2, 3, 5}, {1, 3, 4},
    {2, 4, 5}, {1, 3, 5}}

/-- The projective plane with six vertices. -/
def projectivePlane : AbstractSimplicialComplex (Fin 6) where
  faces := {s | s.Nonempty ∧ ∃ t ∈ projectiveTriangles, s ⊆ t}
  isRelLowerSet_faces := fun {_} ⟨hs, t, ht, hst⟩ =>
    ⟨hs, fun _ hts hne => ⟨hne, t, ht, hts.trans hst⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by revert v; decide⟩

/-- Example. Modulo two the projective plane has a cocycle that is no coboundary. -/
theorem exists_not_isCoboundary_projectivePlane :
    ∃ c : SimplicialCocycle projectivePlane (Multiplicative (ZMod 2)), ¬ c.IsCoboundary := by
  let n : Fin 6 → Fin 6 → ZMod 2 := fun a b =>
    if {a, b} ∈ ({{0, 2}, {0, 3}, {1, 2}, {1, 4}, {3, 4}} : Finset (Finset (Fin 6))) then 1 else 0
  have hn : ∀ t ∈ projectiveTriangles, ∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t, n a b + n b c = n a c := by
    decide
  obtain ⟨c, hc, -⟩ := (SimplicialCocycle.existsUnique_iff (K := projectivePlane)
    (z := fun a b => Multiplicative.ofAdd (n a b))).2 fun s hs a ha b hb c hc =>
      let ⟨t, ht, hst⟩ := hs.2
      congrArg Multiplicative.ofAdd (hn t ht a (hst ha) b (hst hb) c (hst hc))
  refine ⟨c, fun ⟨φ, hφ⟩ => ?_⟩
  have key (a b : Fin 6) (h : {a, b} ∈ projectivePlane) :
      Multiplicative.ofAdd (n a b) = (φ a)⁻¹ * φ b := (hc a b h).symm.trans (hφ a b h)
  have h1 := key 0 1 ⟨by simp, by decide⟩
  have h2 := key 1 3 ⟨by simp, by decide⟩
  have h3 := key 0 3 ⟨by simp, by decide⟩
  have h4 : Multiplicative.ofAdd (n 0 1) * Multiplicative.ofAdd (n 1 3) =
      Multiplicative.ofAdd (n 0 3) := by
    rw [h1, h2, h3]
    group
  exact absurd h4 (by decide)

/-- Property. With integral coefficients every cocycle on the projective plane is a coboundary. -/
theorem isCoboundary_projectivePlane (c : SimplicialCocycle projectivePlane (Multiplicative ℤ)) :
    c.IsCoboundary := by
  obtain ⟨z, hz⟩ : ∃ z : Fin 6 → Fin 6 → ℤ, ∀ a b, (c a b).toAdd = z a b := ⟨_, fun _ _ => rfl⟩
  have h : ∀ a b d, {a, b, d} ∈ projectiveTriangles → z a b + z b d = z a d := fun a b d ht => by
    rw [← hz, ← hz, ← hz]
    exact congrArg Multiplicative.toAdd (c.mul_apply (s := {a, b, d})
      ⟨by simp, _, ht, subset_rfl⟩ (by simp) (by simp) (by simp))
  have h1 := h 0 1 2 (by decide)
  have h2 := h 0 2 3 (by decide)
  have h3 := h 0 3 4 (by decide)
  have h4 := h 0 4 5 (by decide)
  have h5 := h 0 1 5 (by decide)
  have h6 := h 1 2 4 (by decide)
  have h7 := h 2 3 5 (by decide)
  have h8 := h 1 3 4 (by decide)
  have h9 := h 2 4 5 (by decide)
  have h10 := h 1 3 5 (by decide)
  have h0 : z 0 0 = 0 := (hz 0 0).symm.trans (congrArg Multiplicative.toAdd (c.map_self 0))
  have key : ∀ a b, a < b → z a b = -z 0 a + z 0 b := by
    intro a b
    fin_cases a <;> fin_cases b <;> intro hab <;> simp at hab ⊢ <;> omega
  refine isCoboundary_of_lt (c 0) fun a b hab _ => Multiplicative.toAdd.injective ?_
  rw [toAdd_mul, toAdd_inv, hz, hz, hz, key a b hab]

/-- Property. For an abelian group `A` all cocycles are coboundaries exactly when the simplicial
cohomology group `H¹(K; A)` is zero. -/
theorem subsingleton_cohomology_one_iff {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (A : Type*) [AddCommGroup A] :
    Subsingleton (SimplicialCohomology.cohomology K ℤ A 1) ↔
      ∀ c : SimplicialCocycle K (Multiplicative A), c.IsCoboundary := by
  rw [Links.SimplicialCohomology.subsingleton_cohomology_one_iff]
  constructor
  · intro h c
    obtain ⟨φ, hφ⟩ := h (fun x y => (c x y).toAdd) fun x y z hK => congrArg Multiplicative.toAdd
      (c.mul_apply hK (by simp) (by simp) (by simp))
    refine ⟨fun x => .ofAdd (φ x), fun x y hK => Multiplicative.toAdd.injective ?_⟩
    rw [hφ x y hK, sub_eq_neg_add]
    rfl
  · intro h z hz
    obtain ⟨c, hc, -⟩ := (SimplicialCocycle.existsUnique_iff (K := K)
      (z := fun x y => Multiplicative.ofAdd (z x y))).2 fun s hs x hx y hy w hw =>
        congrArg Multiplicative.ofAdd (hz x y w ((K.isRelLowerSet_faces hs).2
          (by simp [Finset.insert_subset_iff, hx, hy, hw]) (Finset.insert_nonempty _ _)))
    obtain ⟨φ, hφ⟩ := h c
    refine ⟨fun x => (φ x).toAdd, fun x y hK => Multiplicative.ofAdd.injective ?_⟩
    rw [← hc x y hK, hφ x y hK, sub_eq_neg_add]
    rfl

/-- Property. The projection is injective on each simplex of the covering. -/
theorem injOn_snd (c : SimplicialCocycle K G) {s : Finset (G × ι)} (hs : s ∈ c.cover) :
    Set.InjOn Prod.snd (s : Set (G × ι)) := by
  intro x hx y hy h
  have h1 : y.1 = x.1 * c x.2 y.2 := hs.2 x hx y hy
  have h2 : c x.2 y.2 = 1 := h ▸ c.map_self x.2
  rw [h2, mul_one] at h1
  exact Prod.ext h1.symm h

/-- Property. The projection is a covering: through every vertex over a vertex of a simplex of `K`
there is exactly one simplex over that simplex. -/
theorem existsUnique_lift (c : SimplicialCocycle K G) {t : Finset ι} (ht : t ∈ K) {i : ι}
    (hi : i ∈ t) (g : G) :
    ∃! s : Finset (G × ι), s ∈ c.cover ∧ (g, i) ∈ s ∧ s.image Prod.snd = t := by
  classical
  refine ⟨t.image fun j => (g * c i j, j), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · rw [Finset.image_image]
    exact (Finset.image_id (s := t)).symm ▸ ht
  · intro x hx y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
    exact (congrArg _ (c.mul_apply ht hi hj hk).symm).trans (mul_assoc _ _ _).symm
  · exact Finset.mem_image.2 ⟨i, hi, Prod.ext ((congrArg _ (c.map_self i)).trans (mul_one g)) rfl⟩
  · rw [Finset.image_image]
    exact Finset.image_id
  · rintro s ⟨hs, hgi, rfl⟩
    ext x
    rw [Finset.mem_image]
    constructor
    · exact fun hx => ⟨x.2, Finset.mem_image_of_mem _ hx, Prod.ext (hs.2 _ hgi x hx).symm rfl⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hj
      rwa [← show y = (g * c i y.2, y.2) from Prod.ext (hs.2 _ hgi y hy) rfl]

/-- Property. A simplex has as many lifts as the group has elements: two for a cocycle modulo
two. -/
theorem card_lifts (c : SimplicialCocycle K G) {t : Finset ι} (ht : t ∈ K) :
    Nat.card {s // s ∈ c.cover ∧ s.image Prod.snd = t} = Nat.card G := by
  obtain ⟨i, hi⟩ := (K.isRelLowerSet_faces ht).1
  choose f hf using fun g => existsUnique_lift c ht hi g
  refine (Nat.card_congr (Equiv.ofBijective
    (fun g => (⟨f g, (hf g).1.1, (hf g).1.2.2⟩ : {s // s ∈ c.cover ∧ s.image Prod.snd = t}))
    ⟨fun g h hgh => ?_, ?_⟩)).symm
  · have h1 : f h = f g := (congrArg Subtype.val hgh).symm
    have h2 : (h, i) ∈ f g := h1 ▸ (hf h).1.2.1
    exact congrArg Prod.fst (injOn_snd c (hf g).1.1 (hf g).1.2.1 h2 rfl)
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
    exact ⟨x.1, Subtype.ext ((hf x.1).2 s ⟨hs, hx, rfl⟩).symm⟩

/-- Example. The triangle above a filled triangle that starts in the sheet `g`, for a group that is
not abelian. -/
theorem fullTriangle_mem_cover
    (c : SimplicialCocycle (⊤ : AbstractSimplicialComplex (Fin 3)) (Equiv.Perm (Fin 3)))
    (g : Equiv.Perm (Fin 3)) : {(g, 0), (g * c 0 1, 1), (g * c 0 1 * c 1 2, 2)} ∈ c.cover := by
  have h1 : c 0 1 * c 1 2 = c 0 2 := c.mul_apply (s := Finset.univ) Finset.univ_nonempty
    (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _)
  obtain ⟨s, ⟨hs, h0, ht⟩, -⟩ := existsUnique_lift c (t := Finset.univ) Finset.univ_nonempty
    (Finset.mem_univ 0) g
  have key : ∀ i, (g * c 0 i, i) ∈ s := fun i => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (ht ▸ Finset.mem_univ i)
    rwa [← show y = (g * c 0 y.2, y.2) from Prod.ext (hs.2 _ h0 y hy) rfl]
  refine (c.cover.isRelLowerSet_faces hs).2 ?_ (Finset.insert_nonempty _ _)
  rw [mul_assoc, h1]
  exact Finset.insert_subset h0
    (Finset.insert_subset (key 1) (Finset.singleton_subset_iff.2 (key 2)))

/-- Property. Left multiplication of the sheets by an element of the group is an automorphism of
the covering. -/
theorem map_mulLeft_mem_iff (c : SimplicialCocycle K G) (g : G) (s : Finset (G × ι)) :
    s.map ((Equiv.mulLeft g).prodCongr (Equiv.refl ι)).toEmbedding ∈ c.cover ↔ s ∈ c.cover := by
  classical
  refine and_congr (by rw [Finset.map_eq_image, Finset.image_image]; rfl)
    ⟨fun h x hx y hy => ?_, ?_⟩
  · exact mul_left_cancel ((h _ (Finset.mem_map_of_mem _ hx) _ (Finset.mem_map_of_mem _ hy)).trans
      (mul_assoc g x.1 (c x.2 y.2)))
  · intro h x hx y hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.1 hy
    exact (congrArg (g * ·) (h x' hx' y' hy')).trans (mul_assoc g x'.1 (c x'.2 y'.2)).symm

/-- Example. The covering of the trivial cocycle consists of one copy of `K` for each element of
the group. -/
theorem mem_cover_of_eq_one (c : SimplicialCocycle K G) (hc : ∀ i j, c i j = 1)
    (s : Finset (G × ι)) :
    s ∈ c.cover ↔ ∃ g, ∃ t ∈ K, s = t.map ⟨Prod.mk g, Prod.mk_right_injective g⟩ := by
  classical
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨x, hx⟩ := Finset.image_nonempty.1 (K.isRelLowerSet_faces h1).1
    have h3 : ∀ y ∈ s, y.1 = x.1 := fun y hy => (h2 x hx y hy).trans (by rw [hc, mul_one])
    refine ⟨x.1, _, h1, ?_⟩
    ext y
    simp only [Finset.mem_map, Finset.mem_image, Function.Embedding.coeFn_mk]
    constructor
    · exact fun hy => ⟨y.2, ⟨y, hy, rfl⟩, Prod.ext (h3 y hy).symm rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rwa [← show z = (x.1, z.2) from Prod.ext (h3 z hz) rfl]
  · rintro ⟨g, t, ht, rfl⟩
    refine ⟨?_, fun x hx y hy => ?_⟩
    · rw [Finset.map_eq_image, Finset.image_image]
      exact (Finset.image_id (s := t)).symm ▸ ht
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hy
      exact ((congrArg (g * ·) (hc i j)).trans (mul_one g)).symm

/-- Example. A cocycle on the hollow triangle with product `-1` around it has a connected double
covering, a hexagon: running once around the triangle leads from one sheet to the other. -/
theorem hexagon (c : SimplicialCocycle hollowTriangle ℤˣ) (h0 : c 0 1 = -1) (h1 : c 1 2 = 1)
    (h2 : c 2 0 = 1) :
    {(1, 0), (-1, 1)} ∈ c.cover ∧ {(-1, 1), (-1, 2)} ∈ c.cover ∧ {(-1, 2), (-1, 0)} ∈ c.cover := by
  have key : ∀ (g h : ℤˣ) (i j : Fin 3), h = g * c i j → {(g, i), (h, j)} ∈ c.cover := by
    rintro g _ i j rfl
    refine ⟨?_, ?_⟩
    · rw [Finset.image_insert, Finset.image_singleton]
      exact ⟨Finset.insert_nonempty _ _, Finset.card_le_two⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      have hi : ∀ i, c i i = 1 := c.map_self
      have hij : c j i = (c i j)⁻¹ := c.map_swap i j
      simp only [hi, hij, mul_one, mul_inv_cancel_right, and_self]
  exact ⟨key _ _ _ _ (by rw [h0]; rfl), key _ _ _ _ (by rw [h1]; rfl),
    key _ _ _ _ (by rw [h2]; rfl)⟩

/-- Non-example. When three vertices span no triangle, there is no triangle above them either. -/
theorem notMem_cover {K : AbstractSimplicialComplex (Fin 3)} (hK : {0, 1, 2} ∉ K)
    (c : SimplicialCocycle K ℤˣ) : {(1, 0), (1, 1), (1, 2)} ∉ c.cover :=
  fun h => hK h.1

end Published2.SimplicialCocycleSanity
