/-
Tests for the elementary discs of a normal surface.
-/
import Canon.Lemmas.Links3.Triangulation.TwoTetrahedra
import Canon.Lemmas.NormalSurface.GluingPieces
import Canon.Lemmas.Topology.FinitePieces
import Canon.NormalSurfaces.Counting
import Canon.Published3.NormalSurface.ElementaryDisc

/-!
# Elementary discs: tests

* `card_elementaryDisc`: a normal surface has as many elementary discs as its coordinates say.
* `eqvGen_adjacent_iff`: two elementary discs lie in one component of the surface exactly when they
  are joined by a chain of adjacent ones.
* `adjacent_symm`, `not_adjacent_of_free`: adjacency is symmetric and needs glued faces.
* `adjacent_triangles`, `not_adjacent_triangles`: the triangles that cut off a corner in two
  tetrahedra with a common face.
-/

namespace Published3

namespace ElementaryDiscSanity

open NormalSurface TwoTetrahedra

variable {n : ℕ} {G : PartialGluing n} {S : Set G.space}

/-- A normal disc is connected. -/
theorem isConnected_of_isNormalDisc {D : Set (stdSimplex ℝ (Fin 4))} (h : IsNormalDisc D) :
    IsConnected D := by
  refine ⟨h.nonempty, ?_⟩
  obtain ⟨φ, c, -, -, -, -, rfl⟩ := h
  refine IsPreconnected.image ?_ φ φ.continuous.continuousOn
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_
  have h1 : Subtype.val '' {x : stdSimplex ℝ (Fin 4) | affineValue c x = 0} =
      stdSimplex ℝ (Fin 4) ∩ {x | ∑ i, c i * x i = 0} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨⟨x, hx⟩, hx', rfl⟩
  rw [h1]
  refine ((convex_stdSimplex ℝ (Fin 4)).inter fun x hx y hy a b _ _ _ => ?_).isPreconnected
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  have h2 : ∑ i, c i * (a • x + b • y) i = a * ∑ i, c i * x i + b * ∑ i, c i * y i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  rw [h2, hx, hy, mul_zero, mul_zero, add_zero]

/-- **The elementary discs of a normal surface** in a tetrahedron are numbered by its normal
coordinates. -/
theorem nonempty_equiv {x : Fin n × Fin 7 → ℕ} (h : NormalSurfaces.HasNormalCoordinates G S x)
    (t : Fin n) : Nonempty (ConnectedComponents
      {y : stdSimplex ℝ (Fin 4) // Quot.mk G.Glued ⟨t, y⟩ ∈ S} ≃ Σ k : Fin 7, Fin (x (t, k))) := by
  obtain ⟨D, hD, hdisj, hS⟩ := h t
  have hnd (p) : IsNormalDisc (D p) := by
    refine (hD p).isNormalDisc ?_ ?_ <;> generalize p.1 = k <;> fin_cases k <;> decide
  obtain ⟨e⟩ := FinitePieces.nonempty_connectedComponents_equiv
    (fun p => isConnected_of_isNormalDisc (hnd p)) (fun p => (hnd p).isClosed) hdisj
  exact ⟨(FinitePieces.connectedComponentsEquiv (Homeomorph.setCongr hS)).trans e⟩

/-- **The number of elementary discs** of a normal surface is the sum of its normal coordinates. -/
theorem card_elementaryDisc {x : Fin n × Fin 7 → ℕ}
    (h : NormalSurfaces.HasNormalCoordinates G S x) :
    Nat.card (ElementaryDisc G S) = ∑ p, x p := by
  have e : ElementaryDisc G S ≃ Σ (t : Fin n) (k : Fin 7), Fin (x (t, k)) :=
    { toFun := fun D => ⟨D.1, D.2⟩
      invFun := fun D => ⟨D.1, D.2⟩ : ElementaryDisc G S ≃ Σ t, ConnectedComponents
        {y : stdSimplex ℝ (Fin 4) // Quot.mk G.Glued ⟨t, y⟩ ∈ S} }.trans
      (Equiv.sigmaCongrRight fun t => (nonempty_equiv h t).some)
  rw [Nat.card_congr e, Fintype.sum_prod_type]
  simp

section Components

/-- The elementary disc at a point of the surface in a tetrahedron. -/
def discAt (t : Fin n) (y : stdSimplex ℝ (Fin 4)) (h : Quot.mk G.Glued ⟨t, y⟩ ∈ S) :
    ElementaryDisc G S :=
  ⟨t, ConnectedComponents.mk ⟨y, h⟩⟩

/-- Two points of the tetrahedra that are the same point of the surface lie in elementary discs that
are joined by a chain of adjacent ones. -/
theorem eqvGen_of_eq {u v : Σ _ : Fin n, stdSimplex ℝ (Fin 4)} (hu : Quot.mk G.Glued u ∈ S)
    (hv : Quot.mk G.Glued v ∈ S) (huv : Quot.mk G.Glued u = Quot.mk G.Glued v) :
    Relation.EqvGen ElementaryDisc.Adjacent (discAt u.1 u.2 hu) (discAt v.1 v.2 hv) := by
  have h1 := Quot.eqvGen_exact huv
  clear huv
  induction h1 with
  | rel u v h => exact .rel _ _ ⟨⟨u.2, hu⟩, ⟨v.2, hv⟩, rfl, rfl, h⟩
  | refl u => exact .refl _
  | symm u v _ ih => exact .symm _ _ (ih hv hu)
  | trans u v w h _ ih ih' =>
    have hm : Quot.mk G.Glued v ∈ S := (Quot.eqvGen_sound h) ▸ hu
    exact .trans _ _ _ (ih hu hm) (ih' hm hv)

/-- A union of classes of elementary discs is closed in the surface. -/
theorem isClosed_union (hcl : ∀ t, IsClosed {y | Quot.mk G.Glued ⟨t, y⟩ ∈ S})
    (hfin : ∀ t, Finite (ConnectedComponents
      {y : stdSimplex ℝ (Fin 4) // Quot.mk G.Glued ⟨t, y⟩ ∈ S}))
    {Q : ElementaryDisc G S → Prop}
    (hQ : ∀ D D', Relation.EqvGen ElementaryDisc.Adjacent D D' → (Q D ↔ Q D')) :
    IsClosed {z : S | ∃ t y h, Quot.mk G.Glued ⟨t, y⟩ = z.1 ∧ Q (discAt t y h)} := by
  have h1 : {z : S | ∃ t y h, Quot.mk G.Glued ⟨t, y⟩ = z.1 ∧ Q (discAt t y h)} =
      Subtype.val ⁻¹' {p : G.space | ∃ t y h, Quot.mk G.Glued ⟨t, y⟩ = p ∧
        Q (discAt (S := S) t y h)} := rfl
  rw [h1]
  refine IsClosed.preimage continuous_subtype_val ?_
  refine isQuotientMap_quot_mk.isClosed_preimage.mp (isClosed_sigma_iff.mpr fun t => ?_)
  have h2 : Sigma.mk t ⁻¹' (Quot.mk G.Glued ⁻¹' {p : G.space | ∃ t y h,
      Quot.mk G.Glued ⟨t, y⟩ = p ∧ Q (discAt (S := S) t y h)}) =
      Subtype.val '' (⋃ c ∈ {c | Q ⟨t, c⟩}, ConnectedComponents.mk ⁻¹' {c} :
        Set {y : stdSimplex ℝ (Fin 4) // Quot.mk G.Glued ⟨t, y⟩ ∈ S}) := by
    ext y
    constructor
    · rintro ⟨t', y', h, he, hq⟩
      have hy : Quot.mk G.Glued ⟨t, y⟩ ∈ S := he ▸ h
      refine ⟨⟨y, hy⟩, Set.mem_iUnion₂.mpr ⟨_, ?_, rfl⟩, rfl⟩
      exact (hQ _ _ (eqvGen_of_eq (u := ⟨t', y'⟩) (v := ⟨t, y⟩) h hy he)).mp hq
    · rintro ⟨⟨y, hy⟩, hc, rfl⟩
      obtain ⟨c, hc, rfl⟩ := Set.mem_iUnion₂.mp hc
      exact ⟨t, y, hy, rfl, hc⟩
  refine (congrArg IsClosed h2).mpr ?_
  refine (hcl t).isClosedEmbedding_subtypeVal.isClosedMap _
    ((Set.toFinite _).isClosed_biUnion fun c _ => ?_)
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [connectedComponents_preimage_singleton]
  exact isClosed_connectedComponent

/-- **The components of a surface**: two points of the surface lie in one connected component
exactly when their elementary discs are joined by a chain of adjacent ones. -/
theorem eqvGen_adjacent_iff (hcl : ∀ t, IsClosed {y | Quot.mk G.Glued ⟨t, y⟩ ∈ S})
    (hfin : ∀ t, Finite (ConnectedComponents
      {y : stdSimplex ℝ (Fin 4) // Quot.mk G.Glued ⟨t, y⟩ ∈ S}))
    {t t' : Fin n} {y y' : stdSimplex ℝ (Fin 4)} (hy : Quot.mk G.Glued ⟨t, y⟩ ∈ S)
    (hy' : Quot.mk G.Glued ⟨t', y'⟩ ∈ S) :
    Relation.EqvGen ElementaryDisc.Adjacent (discAt t y hy) (discAt t' y' hy') ↔
      (ConnectedComponents.mk ⟨_, hy⟩ : ConnectedComponents S) =
        ConnectedComponents.mk ⟨_, hy'⟩ := by
  constructor
  · intro h
    have hc (t : Fin n) : Continuous fun y : {y : stdSimplex ℝ (Fin 4) //
        Quot.mk G.Glued ⟨t, y⟩ ∈ S} => (⟨Quot.mk G.Glued ⟨t, y⟩, y.2⟩ : S) := by
      have h0 : Continuous fun y : {y : stdSimplex ℝ (Fin 4) // Quot.mk G.Glued ⟨t, y⟩ ∈ S} =>
          (Quot.mk G.Glued ⟨t, y⟩ : G.space) :=
        continuous_quot_mk.comp ((continuous_sigmaMk (σ := fun _ : Fin n =>
          stdSimplex ℝ (Fin 4))).comp continuous_subtype_val)
      exact h0.subtype_mk _
    let F (D : ElementaryDisc G S) : ConnectedComponents S :=
      (hc D.1).connectedComponentsMap D.2
    have hF : ∀ D D', Relation.EqvGen ElementaryDisc.Adjacent D D' → F D = F D' := by
      intro D D' h
      induction h with
      | rel D D' h =>
        obtain ⟨y, y', h1, h2, h3⟩ := h
        change (hc D.1).connectedComponentsMap D.2 = (hc D'.1).connectedComponentsMap D'.2
        rw [← h1, ← h2, Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk]
        exact congrArg _ (Subtype.ext (Quot.sound h3))
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact hF _ _ h
  · intro h
    let Q (D : ElementaryDisc G S) : Prop :=
      Relation.EqvGen ElementaryDisc.Adjacent (discAt t y hy) D
    have hQ (D D' : ElementaryDisc G S) (hD : Relation.EqvGen ElementaryDisc.Adjacent D D') :
        Q D ↔ Q D' := ⟨fun h => .trans _ _ _ h hD, fun h => .trans _ _ _ h (.symm _ _ hD)⟩
    let U : Set S := {z | ∃ t y h, Quot.mk G.Glued ⟨t, y⟩ = z.1 ∧ Q (discAt t y h)}
    have hU : IsClosed U := isClosed_union hcl hfin hQ
    have hUc : IsClosed {z : S | ∃ t y h, Quot.mk G.Glued ⟨t, y⟩ = z.1 ∧ ¬ Q (discAt t y h)} :=
      isClosed_union hcl hfin fun D D' hD => not_congr (hQ D D' hD)
    have hcompl : {z : S | ∃ t y h, Quot.mk G.Glued ⟨t, y⟩ = z.1 ∧ ¬ Q (discAt t y h)} = Uᶜ := by
      ext z
      constructor
      · rintro ⟨s, u, hu, he, hq⟩ ⟨s', u', hu', he', hq'⟩
        exact hq ((hQ _ _ (eqvGen_of_eq (u := ⟨s', u'⟩) (v := ⟨s, u⟩) hu' hu
          (he'.trans he.symm))).mp hq')
      · intro hz
        obtain ⟨⟨s, u⟩, hu⟩ := Quot.exists_rep z.1
        have hus : Quot.mk G.Glued ⟨s, u⟩ ∈ S := hu ▸ z.2
        exact ⟨s, u, hus, hu, fun hq => hz ⟨s, u, hus, hu, hq⟩⟩
    have hclopen : IsClopen U := ⟨hU, by rw [← isClosed_compl_iff, ← hcompl]; exact hUc⟩
    have h1 : (⟨_, hy'⟩ : S) ∈ U :=
      hclopen.connectedComponent_subset (x := ⟨_, hy⟩) ⟨t, y, hy, rfl, .refl _⟩
        (ConnectedComponents.coe_eq_coe'.mp h.symm)
    obtain ⟨s, u, hu, he, hq⟩ := h1
    exact .trans _ _ _ hq (eqvGen_of_eq (u := ⟨s, u⟩) (v := ⟨t', y'⟩) hu hy' he)

end Components

/-- The gluing of two faces goes both ways. -/
theorem glued_symm {u v : Σ _ : Fin n, stdSimplex ℝ (Fin 4)} (h : G.Glued u v) : G.Glued v u := by
  obtain ⟨t, y⟩ := u
  obtain ⟨t', y'⟩ := v
  obtain ⟨a, ⟨s, b⟩, σ, hp, h0, hs, hc⟩ := h
  obtain rfl : s = t' := hs
  refine ⟨b, _, _, G.pairing_symm _ _ _ hp, ?_, rfl, fun c => ?_⟩
  · exact (congrArg (y' : Fin 4 → ℝ) (G.pairing_opposite _ _ _ hp)).symm.trans ((hc a).trans h0)
  · exact (hc (σ⁻¹ c)).symm.trans (congrArg (y' : Fin 4 → ℝ) (σ.apply_symm_apply c))

/-- Adjacency is symmetric. -/
theorem adjacent_symm {D D' : ElementaryDisc G S} (h : D.Adjacent D') : D'.Adjacent D := by
  obtain ⟨y, y', hy, hy', h⟩ := h
  exact ⟨y', y, hy', hy, glued_symm h⟩

/-- An elementary disc in a tetrahedron with four free faces is adjacent to no other one. -/
theorem not_adjacent_of_free {D D' : ElementaryDisc G S}
    (h : ∀ a, G.pairing (D.tetrahedron, a) = none) :
    ¬ D.Adjacent D' := by
  rintro ⟨y, y', -, -, a, g, σ, hp, -⟩
  rw [h] at hp
  exact Option.some_ne_none _ hp.symm

section Examples

/-- There is one elementary disc in each tetrahedron. -/
theorem subsingleton_triangles (a : Fin 4) (t : Fin 2) : Subsingleton (ConnectedComponents
    {y : stdSimplex ℝ (Fin 4) // Quot.mk twoTetrahedra.Glued ⟨t, y⟩ ∈ triangles a}) := by
  have h1 : IsPreconnected {y : stdSimplex ℝ (Fin 4) | (y : Fin 4 → ℝ) a = 1 / 2} := by
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_
    have h2 : Subtype.val '' {y : stdSimplex ℝ (Fin 4) | (y : Fin 4 → ℝ) a = 1 / 2} =
        stdSimplex ℝ (Fin 4) ∩ {x | x a = 1 / 2} := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.2, hy⟩
      · rintro ⟨hx, hx'⟩
        exact ⟨⟨x, hx⟩, hx', rfl⟩
    rw [h2]
    exact ((convex_stdSimplex ℝ (Fin 4)).inter
      (convex_hyperplane (LinearMap.proj a : (Fin 4 → ℝ) →ₗ[ℝ] ℝ).isLinear _)).isPreconnected
  have : PreconnectedSpace
      {y : stdSimplex ℝ (Fin 4) // Quot.mk twoTetrahedra.Glued ⟨t, y⟩ ∈ triangles a} :=
    isPreconnected_iff_preconnectedSpace.mp h1
  refine ⟨fun c c' => ?_⟩
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨y', rfl⟩ := ConnectedComponents.surjective_coe c'
  rw [ConnectedComponents.coe_eq_coe', PreconnectedSpace.connectedComponent_eq_univ]
  exact Set.mem_univ y

/-- **Two adjacent triangles**: those that cut off a corner of the common face. -/
theorem adjacent_triangles {a : Fin 4} (ha : a ≠ 3)
    (D D' : ElementaryDisc twoTetrahedra (triangles a))
    (hD : D.tetrahedron = 0) (hD' : D'.tetrahedron = 1) :
    D.Adjacent D' := by
  obtain ⟨t, c⟩ := D
  obtain ⟨t', c'⟩ := D'
  obtain rfl : t = 0 := hD
  obtain rfl : t' = 1 := hD'
  obtain ⟨b, hba, hb⟩ : ∃ b : Fin 4, b ≠ a ∧ b ≠ 3 := by decide +revert
  have h1 : (midpoint a b : Fin 4 → ℝ) a = 1 / 2 := by simp [midpoint_apply, hba.symm]
  have h2 : (midpoint a b : Fin 4 → ℝ) 3 = 0 := by simp [midpoint_apply, ha.symm, hb.symm]
  have := subsingleton_triangles a 0
  have := subsingleton_triangles a 1
  exact ⟨⟨midpoint a b, h1⟩, ⟨midpoint a b, h1⟩, Subsingleton.elim _ _, Subsingleton.elim _ _,
    3, (1, 3), 1, rfl, h2, rfl, fun _ => rfl⟩

/-- **Two triangles that are not adjacent**: those that cut off the corners off the common face. -/
theorem not_adjacent_triangles (D D' : ElementaryDisc twoTetrahedra (triangles 3)) :
    ¬ D.Adjacent D' := by
  rintro ⟨y, y', -, -, a, g, σ, hp, h0, -⟩
  simp only [twoTetrahedra] at hp
  split_ifs at hp with ha
  obtain rfl : a = 3 := ha
  have h1 : (y.1 : Fin 4 → ℝ) 3 = 1 / 2 := y.2
  have h2 : (y.1 : Fin 4 → ℝ) 3 = 0 := h0
  rw [h1] at h2
  norm_num at h2

end Examples

end ElementaryDiscSanity

end Published3
