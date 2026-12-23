/-
Tests for the face pairing graph of a gluing of tetrahedra and for unions of components.
-/
import Canon.Geometry.Hyperbolic.FigureEight
import Canon.Published2.GluingComponents
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Connected.Clopen

/-!
# Tests for the face pairing graph

* The gluing of the figure-eight knot complement: two vertices linked by four edges, no loop.
* One tetrahedron whose faces are glued in pairs: one vertex with two loops.
* A gluing of `n` tetrahedra has a face pairing graph with `2 n` edges.
* A gluing is connected exactly when the glued space is.
* The gluing of a union `S` of components: its space is the open and closed subspace of the glued
  space that the tetrahedra in `S` cover, and the gluing of a single component is connected.
-/

namespace Published2.GluingComponents.Sanity

universe u

open Topology
open scoped Graph

variable {τ : Type u} {g : TetrahedralGluing τ}

/-- An edge links the tetrahedra `t` and `t'` when it consists of a face of `t` and a face of `t'`
that are glued to each other. -/
theorem isLink_iff {e : Sym2 (τ × Fin 4)} {t t' : τ} : (facePairingGraph g).IsLink e t t' ↔
    ∃ f, s(f, g.partner f) = e ∧ f.1 = t ∧ (g.partner f).1 = t' := by
  constructor
  · rintro ⟨⟨f, rfl⟩, h⟩
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.1 h
    · exact ⟨f, rfl, h1, h2⟩
    · exact ⟨g.partner f, by rw [g.partner_partner, Sym2.eq_swap], h2, by rwa [g.partner_partner]⟩
  · rintro ⟨f, rfl, rfl, rfl⟩
    exact ⟨⟨f, rfl⟩, rfl⟩

/-- Two tetrahedra are adjacent when some face of the first is glued to a face of the second. -/
theorem adj_iff {t t' : τ} :
    (facePairingGraph g).Adj t t' ↔ ∃ a : Fin 4, (g.partner (t, a)).1 = t' := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨f, -, rfl, rfl⟩ := isLink_iff.1 he
    exact ⟨f.2, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, isLink_iff.2 ⟨(t, a), rfl, rfl, rfl⟩⟩

/-- The edges of the face pairing graph are the pairs of glued faces. -/
theorem mem_edgeSet_iff {e : Sym2 (τ × Fin 4)} :
    e ∈ E(facePairingGraph g) ↔ ∃ f, s(f, g.partner f) = e := by
  constructor
  · rintro ⟨t, t', h⟩
    obtain ⟨f, h, -⟩ := isLink_iff.1 h
    exact ⟨f, h⟩
  · rintro ⟨f, rfl⟩
    exact ⟨_, _, isLink_iff.2 ⟨f, rfl, rfl, rfl⟩⟩

/-- **The number of edges.** The face pairing graph of `n` tetrahedra has `2 n` edges. -/
theorem ncard_edgeSet [Finite τ] : E(facePairingGraph g).ncard = 2 * Nat.card τ := by
  classical
  have := Fintype.ofFinite τ
  have h1 : E(facePairingGraph g) =
      ((Finset.univ.image fun f => s(f, g.partner f) : Finset (Sym2 (τ × Fin 4))) : Set _) := by
    ext e
    simp [mem_edgeSet_iff]
  rw [h1, Set.ncard_coe_finset]
  have h2 := Finset.card_eq_sum_card_image (fun f => s(f, g.partner f)) Finset.univ
  have h3 : ∀ e ∈ Finset.univ.image (fun f => s(f, g.partner f)),
      (Finset.univ.filter fun f => s(f, g.partner f) = e).card = 2 := by
    intro e he
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 he
    have : (Finset.univ.filter fun f' => s(f', g.partner f') = s(f, g.partner f)) =
        {f, g.partner f} := by
      ext f'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Sym2.eq_iff]
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩)
        · exact Or.inl h
        · exact Or.inr h
      · rintro (rfl | rfl)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, g.partner_partner f⟩
    rw [this, Finset.card_pair (g.partner_ne f).symm]
  rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin] at h2
  rw [Nat.card_eq_fintype_card]
  omega

/-- **The figure-eight knot complement.** Its two tetrahedra are linked by four edges, and there is
no loop. -/
theorem figureEightKnot :
    {e | (facePairingGraph FigureEightKnot.gluing).IsLink e 0 1}.ncard = 4 ∧
      ∀ t, ¬ (facePairingGraph FigureEightKnot.gluing).Adj t t := by
  constructor
  · have : {e | (facePairingGraph FigureEightKnot.gluing).IsLink e 0 1} =
        ((Finset.univ.image fun a : Fin 4 => s(((0 : Fin 2), a),
          FigureEightKnot.gluing.partner (0, a)) : Finset (Sym2 (Fin 2 × Fin 4))) : Set _) := by
      ext e
      simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_range, isLink_iff]
      constructor
      · rintro ⟨⟨t, a⟩, rfl, h, -⟩
        obtain rfl : t = 0 := h
        exact ⟨a, rfl⟩
      · rintro ⟨a, rfl⟩
        exact ⟨(0, a), rfl, rfl, rfl⟩
    rw [this, Set.ncard_coe_finset]
    decide
  · intro t
    rw [adj_iff]
    revert t
    decide

/-- One tetrahedron whose faces `0` and `1`, and whose faces `2` and `3`, are glued to each other by
the exchange of these labels. -/
def oneTetrahedron : TetrahedralGluing (Fin 1) where
  partner f := (f.1, Equiv.swap 0 1 (Equiv.swap 2 3 f.2))
  vertexMap f := if f.2 = 0 ∨ f.2 = 1 then Equiv.swap 0 1 else Equiv.swap 2 3
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- **Loops.** The face pairing graph of this tetrahedron has two loops. -/
theorem ncard_oneTetrahedron :
    {e | (facePairingGraph oneTetrahedron).IsLoopAt e 0}.ncard = 2 := by
  have : {e | (facePairingGraph oneTetrahedron).IsLoopAt e 0} =
      ((Finset.univ.image fun f : Fin 1 × Fin 4 => s(f, oneTetrahedron.partner f) :
        Finset (Sym2 (Fin 1 × Fin 4))) : Set _) := by
    ext e
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range,
      Graph.IsLoopAt, isLink_iff]
    constructor
    · rintro ⟨f, rfl, -, -⟩
      exact ⟨f, rfl⟩
    · rintro ⟨f, rfl⟩
      exact ⟨f, rfl, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rw [this, Set.ncard_coe_finset]
  decide

/-- Two tetrahedra, each with its faces glued to each other as in `oneTetrahedron`. -/
def twoTetrahedra : TetrahedralGluing (Fin 2) where
  partner f := (f.1, Equiv.swap 0 1 (Equiv.swap 2 3 f.2))
  vertexMap f := if f.2 = 0 ∨ f.2 = 1 then Equiv.swap 0 1 else Equiv.swap 2 3
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- **A gluing that is not connected.** No face of the first of these two tetrahedra is glued to a
face of the second. -/
theorem not_isConnected_twoTetrahedra : ¬ IsConnected twoTetrahedra := by
  intro h
  have h1 : ∀ t, Relation.ReflTransGen (facePairingGraph twoTetrahedra).Adj 0 t → t = 0 := by
    intro t ht
    induction ht with
    | refl => rfl
    | tail _ h2 ih =>
      subst ih
      obtain ⟨a, rfl⟩ := adj_iff.1 h2
      rfl
  exact absurd (h1 1 (h 0 1).2) (by decide)

/-- The first of the two tetrahedra is the gluing `oneTetrahedron`. -/
theorem restrict_twoTetrahedra :
    (restrict twoTetrahedra {0} fun _ h => h).IsIso oneTetrahedron :=
  ⟨Equiv.ofUnique _ _, fun _ => 1, fun f => ⟨by simp [restrict, twoTetrahedra, oneTetrahedron],
    by simp [restrict, twoTetrahedra, oneTetrahedron]⟩⟩

/-- The gluing of the figure-eight knot complement is connected. -/
theorem isConnected_figureEightKnot : IsConnected FigureEightKnot.gluing := by
  intro t t'
  refine ⟨trivial, ?_⟩
  by_cases h : t = t'
  · exact h ▸ .refl
  · refine .single (adj_iff.2 ⟨0, ?_⟩)
    revert t t'
    decide

/-- **The glued space.** A gluing is connected exactly when its glued space is. -/
theorem isConnected_iff_preconnectedSpace : IsConnected g ↔ PreconnectedSpace g.space := by
  have h0 : ∀ a : Fin 4, a ≠ a + 1 := by decide
  classical
  -- the image of a tetrahedron lies in one component of the glued space
  have hcont : ∀ t, Continuous fun x : stdSimplex ℝ (Fin 4) =>
      (Quot.mk g.Glued ⟨t, x⟩ : g.space) := fun t => continuous_quot_mk.comp continuous_sigmaMk
  have htet : ∀ t (x x' : stdSimplex ℝ (Fin 4)), connectedComponent (Quot.mk g.Glued ⟨t, x⟩) =
      connectedComponent (Quot.mk g.Glued ⟨t, x'⟩) := fun t x x' => by
    have : PreconnectedSpace (stdSimplex ℝ (Fin 4)) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin 4)).isPreconnected
    exact connectedComponent_eq ((isPreconnected_range (hcont t)).subset_connectedComponent
      ⟨x, rfl⟩ ⟨x', rfl⟩)
  constructor
  · intro h
    -- linked tetrahedra share a vertex
    have hadj : ∀ t t', (facePairingGraph g).Adj t t' → ∀ x x',
        connectedComponent (Quot.mk g.Glued ⟨t, x⟩) =
          connectedComponent (Quot.mk g.Glued ⟨t', x'⟩) := by
      intro t t' ht x x'
      obtain ⟨a, rfl⟩ := adj_iff.1 ht
      have hv : g.vertex t (a + 1) = g.vertex (g.partner (t, a)).1 (g.vertexMap (t, a) (a + 1)) :=
        Quot.sound ⟨a, Pi.single_eq_of_ne (h0 a) _, rfl, fun c => by
          simp [Pi.single_apply]⟩
      exact (htet _ _ _).trans ((congrArg connectedComponent hv).trans (htet _ _ _))
    have hall : ∀ t t' x x', connectedComponent (Quot.mk g.Glued ⟨t, x⟩) =
        connectedComponent (Quot.mk g.Glued ⟨t', x'⟩) := fun t t' => by
      induction (h t t').2 with
      | refl => exact htet t
      | tail _ h1 ih => exact fun x x' => (ih x x').trans (hadj _ _ h1 x' x')
    refine preconnectedSpace_iff_connectedComponent.2 fun p => Set.eq_univ_of_forall fun q => ?_
    induction p using Quot.ind with | mk p =>
    induction q using Quot.ind with | mk q =>
    rw [hall p.1 q.1 p.2 q.2]
    exact mem_connectedComponent
  · intro h t t'
    let F : g.space → Bool := Quot.lift (fun p => decide ((facePairingGraph g).Reachable t p.1))
      fun p q hpq => by
        obtain ⟨a, -, hq, -⟩ := hpq
        have ha : (facePairingGraph g).Adj p.1 q.1 := adj_iff.2 ⟨a, hq⟩
        exact decide_eq_decide.2 ⟨fun hp => ⟨trivial, hp.2.tail ha⟩,
          fun hp => ⟨trivial, hp.2.tail ha.symm⟩⟩
    have hF : Continuous F := continuous_quot_lift _ (continuous_sigma fun t' =>
      (continuous_const : Continuous fun _ : stdSimplex ℝ (Fin 4) =>
        decide ((facePairingGraph g).Reachable t t')))
    have := PreconnectedSpace.constant h hF (x := g.vertex t 0) (y := g.vertex t' 0)
    have h1 : F (g.vertex t 0) = true := decide_eq_true ⟨trivial, .refl⟩
    rw [h1] at this
    exact of_decide_eq_true this.symm

/-- **The subcomplex.** The glued space of the tetrahedra in `S` is an open and closed subspace of
the glued space of `g`, embedded by the identity of each tetrahedron. -/
theorem exists_embedding_restrict (S : Set τ) (hS : ∀ f, f.1 ∈ S → (g.partner f).1 ∈ S) :
    ∃ ι : (restrict g S hS).space → g.space, IsOpenEmbedding ι ∧ IsClosedEmbedding ι ∧
      ∀ (t : S) (x : stdSimplex ℝ (Fin 4)), ι (Quot.mk _ ⟨t, x⟩) = Quot.mk _ ⟨(t : τ), x⟩ := by
  classical
  have hmem : ∀ f, (g.partner f).1 ∈ S ↔ f.1 ∈ S := fun f =>
    ⟨fun h => by simpa [g.partner_partner] using hS _ h, hS f⟩
  let ι : (restrict g S hS).space → g.space :=
    Quot.map (fun p => ⟨(p.1 : τ), p.2⟩) fun p q ⟨a, ha, hq, hc⟩ =>
      ⟨a, ha, congrArg Subtype.val hq, hc⟩
  have hιc : Continuous ι := continuous_quot_lift _
    (continuous_quot_mk.comp (continuous_sigma fun t =>
      continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4)) (i := t)))
  -- a left inverse of the inclusion
  let ρ : g.space → Option (restrict g S hS).space := Quot.lift
    (fun p => if h : p.1 ∈ S then some (Quot.mk _ ⟨⟨p.1, h⟩, p.2⟩) else none) <| by
      rintro ⟨t, x⟩ ⟨t', x'⟩ ⟨a, ha, rfl, hc⟩
      by_cases h : t ∈ S
      · have h' := hS (t, a) h
        simp only [h, h', dite_true]
        exact congrArg some (Quot.sound ⟨a, ha, rfl, hc⟩)
      · have h' := mt (hmem (t, a)).1 h
        simp only [h, h', dite_false]
  have hρ : ∀ p, ρ (ι p) = some p := fun p => by
    induction p using Quot.ind with | mk p =>
    exact dif_pos p.1.2
  have hinj : Function.Injective ι := fun p q h =>
    Option.some_injective _ ((hρ p).symm.trans ((congrArg ρ h).trans (hρ q)))
  have hopen : IsOpenMap ι := by
    intro V hV
    have : IsOpen {p : Σ _ : τ, stdSimplex ℝ (Fin 4) | Quot.mk g.Glued p ∈ ι '' V} := by
      refine isOpen_sigma_iff.2 fun t => ?_
      by_cases ht : t ∈ S
      · have h1 : Continuous fun x : stdSimplex ℝ (Fin 4) =>
            (Quot.mk _ ⟨⟨t, ht⟩, x⟩ : (restrict g S hS).space) :=
          continuous_quot_mk.comp continuous_sigmaMk
        convert hV.preimage h1 using 1
        ext x
        constructor
        · rintro ⟨p, hp, he⟩
          have := hinj (a₁ := p) (a₂ := Quot.mk _ ⟨⟨t, ht⟩, x⟩) he
          rwa [this] at hp
        · exact fun hx => ⟨_, hx, rfl⟩
      · convert isOpen_empty using 1
        ext x
        refine iff_of_false ?_ id
        rintro ⟨p, -, he⟩
        have h1 := congrArg ρ he
        rw [hρ] at h1
        have h2 : ρ (Quot.mk g.Glued ⟨t, x⟩) = none := dif_neg ht
        rw [h2] at h1
        exact Option.some_ne_none _ h1
    exact this
  have hemb : IsOpenEmbedding ι := .of_continuous_injective_isOpenMap hιc hinj hopen
  refine ⟨ι, hemb, ⟨hemb.isEmbedding, ?_⟩, fun _ _ => rfl⟩
  -- the other tetrahedra cover an open set
  have : IsOpen (Quot.mk g.Glued ⁻¹' (Set.range ι)ᶜ) := by
    refine isOpen_sigma_iff.2 fun t => ?_
    by_cases ht : t ∈ S
    · convert isOpen_empty using 1
      ext x
      exact iff_of_false (fun h => h ⟨Quot.mk _ ⟨⟨t, ht⟩, x⟩, rfl⟩) id
    · convert isOpen_univ using 1
      ext x
      refine iff_of_true ?_ trivial
      rintro ⟨p, he⟩
      have h1 := congrArg ρ he
      rw [hρ] at h1
      have h2 : ρ (Quot.mk g.Glued ⟨t, x⟩) = none := dif_neg ht
      rw [h2] at h1
      exact Option.some_ne_none _ h1
  exact ⟨this⟩

/-- Tetrahedra in `S` are linked in the restricted gluing exactly when they are linked in `g`. -/
theorem adj_restrict_iff (S : Set τ) (hS : ∀ f, f.1 ∈ S → (g.partner f).1 ∈ S) {t t' : S} :
    (facePairingGraph (restrict g S hS)).Adj t t' ↔ (facePairingGraph g).Adj (t : τ) t' := by
  rw [adj_iff, adj_iff]
  exact exists_congr fun a => Subtype.ext_iff

/-- **Components.** The gluing of the tetrahedra that are joined to a given one is connected. -/
theorem isConnected_restrict_component (t₀ : τ) :
    IsConnected (restrict g {t | (facePairingGraph g).Reachable t₀ t} fun f hf =>
      ⟨trivial, hf.2.tail (adj_iff.2 ⟨f.2, rfl⟩)⟩) := by
  let S := {t | (facePairingGraph g).Reachable t₀ t}
  have hS : ∀ f : τ × Fin 4, f.1 ∈ S → (g.partner f).1 ∈ S := fun f hf =>
    ⟨trivial, hf.2.tail (adj_iff.2 ⟨f.2, rfl⟩)⟩
  let G := facePairingGraph (restrict g S hS)
  -- a chain from `t₀` stays in the component
  have key : ∀ t (ht : t ∈ S), Relation.ReflTransGen G.Adj ⟨t₀, trivial, .refl⟩ ⟨t, ht⟩ := by
    rintro t ⟨h0, ht⟩
    induction ht with
    | refl => exact .refl
    | tail h1 h2 ih => exact ih.tail ((adj_restrict_iff S hS).2 h2)
  have hsymm : Std.Symm (Relation.ReflTransGen G.Adj) := inferInstance
  exact fun t t' => ⟨trivial, (hsymm.symm _ _ (key t t.2)).trans (key t' t'.2)⟩

/-- The gluing of all tetrahedra is the gluing itself. -/
theorem isIso_restrict_univ : (restrict g Set.univ fun _ _ => trivial).IsIso g :=
  ⟨Equiv.Set.univ τ, fun _ => 1, fun f => by simp [restrict]⟩

end Published2.GluingComponents.Sanity
