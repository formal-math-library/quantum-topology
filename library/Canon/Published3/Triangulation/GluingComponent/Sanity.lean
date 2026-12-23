/-
Tests for the components of triangulations by glued tetrahedra.
-/
import Canon.Published3.Triangulation.GluingComponent
import Canon.Models.DoubledTetrahedron
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Connected.Clopen
import Canon.Lemmas.Links3.Triangulation.GluingComponents

/-!
# Tests: components of triangulations

* The space glued from the component of a tetrahedron is the connected component of that
  tetrahedron in the whole space.
* Each tetrahedron lies in its own component, and all tetrahedra of a component have that component.
* A tetrahedron whose faces are glued to each other is a component by itself.
* The two tetrahedra of the doubled tetrahedron form one component.
* The component is the restriction of the triangulation to the tetrahedra that the face pairing
  graph joins to the given one.
-/

namespace Published3.gluingComponent.Sanity

open Topology

universe u

variable {τ : Type u} (g : TetrahedralGluing τ)

theorem mem_self (t : τ) : t ∈ componentTetrahedra g t := Relation.ReflTransGen.refl

/-- Passing through a face can be undone. -/
theorem step_symm {s s' : τ} (h : ∃ a : Fin 4, (g.partner (s, a)).1 = s') :
    ∃ a : Fin 4, (g.partner (s', a)).1 = s := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨(g.partner (s, a)).2, congrArg Prod.fst (g.partner_partner (s, a))⟩

theorem mem_symm {s t : τ} (h : s ∈ componentTetrahedra g t) : t ∈ componentTetrahedra g s := by
  induction h with
  | refl => exact mem_self g t
  | tail _ h ih => exact Relation.ReflTransGen.head (step_symm g h) ih

/-- All tetrahedra of a component have this component. -/
theorem eq_of_mem {s t : τ} (h : s ∈ componentTetrahedra g t) :
    componentTetrahedra g s = componentTetrahedra g t :=
  Set.ext fun _ => ⟨fun h' => h.trans h', fun h' => (mem_symm g h).trans h'⟩

/-- A tetrahedron whose faces are glued to each other is a component by itself. -/
theorem eq_singleton {t : τ} (h : ∀ a : Fin 4, (g.partner (t, a)).1 = t) :
    componentTetrahedra g t = {t} := by
  refine Set.Subset.antisymm (fun s hs => ?_) (by rintro _ rfl; exact mem_self g _)
  induction hs with
  | refl => rfl
  | tail _ hs ih =>
    obtain ⟨a, rfl⟩ := hs
    rw [ih]
    exact h a

variable {g}

theorem mem_iff_of_glued (t : τ) {x y : Σ _ : τ, stdSimplex ℝ (Fin 4)} (h : g.Glued x y) :
    x.1 ∈ componentTetrahedra g t ↔ y.1 ∈ componentTetrahedra g t := by
  obtain ⟨a, -, ha, -⟩ := h
  exact ⟨fun h => h.tail ⟨a, ha⟩, fun h => h.tail (step_symm g ⟨a, ha⟩)⟩

variable (g)

/-- The map of the space of a component into the whole space. -/
def inclusion (t : τ) : (gluingComponent g t).space → g.space :=
  Quot.map (fun x => ⟨x.1, x.2⟩) fun _ _ ⟨a, h₀, h₁, h₂⟩ => ⟨a, h₀, congrArg Subtype.val h₁, h₂⟩

open Classical in
/-- The map back, which sends all other components to one point. -/
noncomputable def retraction (t : τ) : g.space → (gluingComponent g t).space :=
  Quot.lift (fun x => if h : x.1 ∈ componentTetrahedra g t then Quot.mk _ ⟨⟨x.1, h⟩, x.2⟩
    else (gluingComponent g t).vertex ⟨t, mem_self g t⟩ 0) fun x y hxy => by
      have h := mem_iff_of_glued t hxy
      by_cases hx : x.1 ∈ componentTetrahedra g t
      · rw [dif_pos hx, dif_pos (h.1 hx)]
        obtain ⟨a, h₀, h₁, h₂⟩ := hxy
        exact Quot.sound ⟨a, h₀, Subtype.ext h₁, h₂⟩
      · rw [dif_neg hx, dif_neg fun hy => hx (h.2 hy)]

theorem continuous_inclusion (t : τ) : Continuous (inclusion g t) :=
  continuous_quot_lift _ (continuous_quot_mk.comp
    (continuous_sigma fun s => continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4))
      (i := (s : τ))))

theorem continuous_retraction (t : τ) : Continuous (retraction g t) := by
  refine continuous_quot_lift _ (continuous_sigma fun s => ?_)
  by_cases hs : s ∈ componentTetrahedra g t
  · simp only [hs, dif_pos]
    exact continuous_quot_mk.comp (continuous_sigmaMk
      (σ := fun _ : componentTetrahedra g t => stdSimplex ℝ (Fin 4)) (i := ⟨s, hs⟩))
  · simp only [hs]
    exact continuous_const

theorem isEmbedding_inclusion (t : τ) : IsEmbedding (inclusion g t) := by
  refine Function.LeftInverse.isEmbedding (f := retraction g t) ?_ (continuous_retraction g t)
    (continuous_inclusion g t)
  rintro ⟨x⟩
  exact dif_pos x.1.2

theorem range_inclusion (t : τ) : Set.range (inclusion g t) =
    {p | ∃ s ∈ componentTetrahedra g t, ∃ y, Quot.mk g.Glued ⟨s, y⟩ = p} := by
  ext p
  constructor
  · rintro ⟨⟨x⟩, rfl⟩
    exact ⟨x.1, x.1.2, x.2, rfl⟩
  · rintro ⟨s, hs, y, rfl⟩
    exact ⟨Quot.mk _ ⟨⟨s, hs⟩, y⟩, rfl⟩

/-- The tetrahedra of a component fill a set that is open and closed. -/
theorem isClopen_range (t : τ) : IsClopen (Set.range (inclusion g t)) := by
  have h : Quot.mk g.Glued ⁻¹' Set.range (inclusion g t) =
      Sigma.fst ⁻¹' componentTetrahedra g t := by
    ext x
    rw [range_inclusion]
    constructor
    · rintro ⟨s, hs, y, hy⟩
      have := congrArg (Quot.lift (fun x : Σ _ : τ, stdSimplex ℝ (Fin 4) =>
        x.1 ∈ componentTetrahedra g t) fun _ _ h => propext (mem_iff_of_glued t h)) hy
      exact this.mp hs
    · exact fun hx => ⟨x.1, hx, x.2, rfl⟩
  have hc : ∀ A : Set τ, IsOpen (Sigma.fst ⁻¹' A : Set (Σ _ : τ, stdSimplex ℝ (Fin 4))) :=
    fun A => isOpen_sigma_iff.2 fun s => isOpen_const (p := s ∈ A)
  refine ⟨?_, ?_⟩
  · rw [← isOpen_compl_iff, ← isQuotientMap_quot_mk.isOpen_preimage, Set.preimage_compl, h]
    exact hc (componentTetrahedra g t)ᶜ
  · rw [← isQuotientMap_quot_mk.isOpen_preimage, h]
    exact hc _

/-- The points of one tetrahedron lie in one connected component. -/
theorem connectedComponent_eq_of_tetrahedron (t : τ) (x y : stdSimplex ℝ (Fin 4)) :
    connectedComponent (Quot.mk g.Glued ⟨t, x⟩) = connectedComponent (Quot.mk g.Glued ⟨t, y⟩) := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin 4)) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 4)).isPreconnected
  have hc : IsPreconnected (Set.range fun z : stdSimplex ℝ (Fin 4) => Quot.mk g.Glued ⟨t, z⟩) :=
    isPreconnected_range (continuous_quot_mk.comp
      (continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4))))
  exact connectedComponent_eq (hc.subset_connectedComponent ⟨x, rfl⟩ ⟨y, rfl⟩)

/-- The space glued from the component of a tetrahedron is, by an embedding that keeps every
tetrahedron, the connected component of that tetrahedron in the whole space. -/
theorem range_eq_connectedComponent (t : τ) (x : stdSimplex ℝ (Fin 4)) :
    Set.range (inclusion g t) = connectedComponent (Quot.mk g.Glued ⟨t, x⟩) := by
  refine Set.Subset.antisymm ?_ ((isClopen_range g t).connectedComponent_subset
    ⟨Quot.mk _ ⟨⟨t, mem_self g t⟩, x⟩, rfl⟩)
  rw [range_inclusion]
  rintro _ ⟨s, hs, y, rfl⟩
  suffices h : ∀ y, connectedComponent (Quot.mk g.Glued ⟨s, y⟩) =
      connectedComponent (Quot.mk g.Glued ⟨t, x⟩) from h y ▸ mem_connectedComponent
  clear y
  induction hs with
  | refl => exact fun y => connectedComponent_eq_of_tetrahedron g t y x
  | @tail s s' _ hs ih =>
    intro y
    obtain ⟨a, rfl⟩ := hs
    obtain ⟨c, hc⟩ : ∃ c : Fin 4, c ≠ a := exists_ne a
    rw [connectedComponent_eq_of_tetrahedron g _ y
      ⟨Pi.single (g.vertexMap (s, a) c) 1, single_mem_stdSimplex ℝ _⟩,
      ← ih ⟨Pi.single c 1, single_mem_stdSimplex ℝ c⟩]
    refine congrArg connectedComponent (Quot.sound ⟨a, ?_, rfl, fun b => ?_⟩).symm
    · simp [hc.symm]
    · simp [Pi.single_apply]

/-- The doubled tetrahedron has one component, with both tetrahedra. -/
theorem double (t : Fin 2) :
    componentTetrahedra Canon.Models.DoubledTetrahedron.doubleGluing t = Set.univ := by
  refine Set.eq_univ_of_forall fun s => ?_
  by_cases h : s = t
  · exact h ▸ mem_self _ _
  · refine Relation.ReflTransGen.single ⟨0, ?_⟩
    revert s t
    decide

/-- The component of a tetrahedron is the restriction of the triangulation to the tetrahedra that the
face pairing graph joins to it. -/
theorem eq_restrict (t : τ) :
    (gluingComponent g t = Published2.GluingComponents.restrict g (componentTetrahedra g t)
      fun f hf => hf.tail ⟨f.2, rfl⟩) ∧ componentTetrahedra g t =
        {s | (Published2.GluingComponents.facePairingGraph g).Reachable t s} :=
  ⟨gluingComponent_eq_restrict g t, componentTetrahedra_eq g t⟩

end Published3.gluingComponent.Sanity
