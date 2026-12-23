/-
Gluing the homeomorphisms between two manifolds.
-/
import Canon.StatementNotions.PLHomeoGroup

/-!
# Gluing homeomorphisms

Let `X'` and `Y'` be obtained from the manifolds `X` and `Y` by gluing two parts of the boundary.
A homeomorphism from `X` to `Y` that matches the points glued to each other induces one from `X'` to
`Y'`.

## Main definitions

* `PLBlob.Gluing.IsCompatible g g' φ φ'`: the homeomorphism `φ` of the boundaries matches the points
  that are glued to each other, and induces the homeomorphism `φ'` of the boundaries after gluing.
* `PLBlob.Gluing.IsCompatible.homeoChainsMap h K`: the gluing map of the chains on homeomorphisms.
-/

open CategoryTheory Function Set Topology

universe w

noncomputable section

namespace PLBlob.Gluing

variable {k : ℕ} {X X' Y Y' : Manifold (k + 1)}

theorem isQuotientMap_proj (g : Gluing X X') : IsQuotientMap g.proj :=
  g.isPL_proj.continuous.isClosedMap.isQuotientMap g.isPL_proj.continuous g.proj_surjective

/-- The boundary of the glued manifold comes from the boundary. -/
theorem mem_range_incl_of_proj (g : Gluing X X') {x : X} (hx : g.proj x ∈ range X'.incl) :
    x ∈ range X.incl := by
  by_contra hne
  have hO : IsOpen (range X.incl)ᶜ :=
    (isCompact_range X.isPL_incl.continuous).isClosed.isOpen_compl
  have hf : IsOpenEmbedding fun y : ((range X.incl)ᶜ : Set X) => g.proj y := by
    refine .of_continuous_injective_isOpenMap
      (g.isPL_proj.continuous.comp continuous_subtype_val) (fun y z hyz => ?_) fun s hs => ?_
    · obtain h | ⟨p, h | h⟩ := (g.proj_eq_iff y z).1 hyz
      · exact Subtype.ext h
      all_goals exact (y.2 (h.1 ▸ mem_range_self _)).elim
    · rw [← g.isQuotientMap_proj.isOpen_preimage]
      convert hO.isOpenMap_subtype_val s hs using 1
      ext z
      constructor
      · rintro ⟨y, hy, hyz⟩
        obtain h | ⟨p, h | h⟩ := (g.proj_eq_iff y z).1 hyz
        · exact ⟨y, hy, h⟩
        all_goals exact (y.2 (h.1 ▸ mem_range_self _)).elim
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, rfl⟩
  exact hne <| Manifold.mem_range_incl_iff.2 <|
    (TopManifold.mem_boundary_iff_of_isOpenEmbedding hO.isOpenEmbedding_subtypeVal ⟨x, hne⟩).2 <|
      (TopManifold.mem_boundary_iff_of_isOpenEmbedding hf ⟨x, hne⟩).1 <|
        Manifold.mem_range_incl_iff.1 hx

/-- The gluings `g` and `g'` of two manifolds are **compatible** with a homeomorphism `φ` of the
boundaries before gluing and `φ'` of the boundaries after it: `φ` matches the points that are glued
to each other, and it induces `φ'`.

See more: morrison-walker-blob-complex p.40
Convention: p.40 speaks of compatible splittings without an explanation; this is what its gluing map needs. -/
structure IsCompatible (g : Gluing X X') (g' : Gluing Y Y')
    (φ : PLHomeo X.boundary.carrier Y.boundary.carrier)
    (φ' : PLHomeo X'.boundary.carrier Y'.boundary.carrier) : Prop where
  proj_eq_iff (x y) : g'.proj (Y.incl (φ x)) = g'.proj (Y.incl (φ y)) ↔
    g.proj (X.incl x) = g.proj (X.incl y)
  proj_eq (x z) : g.proj (X.incl x) = X'.incl z → g'.proj (Y.incl (φ x)) = Y'.incl (φ' z)

/-- A gluing is compatible with the identity of the boundary. -/
theorem isCompatible_one (g : Gluing X X') : IsCompatible g g 1 1 :=
  ⟨fun _ _ => Iff.rfl, fun _ _ => id⟩

/-- The map of the glued manifolds induced by the map `f`.  It does not depend on the chosen
preimages under `g.proj` if `f` matches the points that are glued to each other: see
`IsCompatible.descend_proj`. -/
def descend (g : Gluing X X') (g' : Gluing Y Y') (f : X → Y) (z : X') : Y' :=
  g'.proj (f (surjInv g.proj_surjective z))

namespace IsCompatible

variable {g : Gluing X X'} {g' : Gluing Y Y'} {φ : PLHomeo X.boundary.carrier Y.boundary.carrier}
  {φ' : PLHomeo X'.boundary.carrier Y'.boundary.carrier} (h : IsCompatible g g' φ φ')
include h

/-- A bijection that extends `φ` matches the points that are glued to each other. -/
theorem proj_apply_eq_iff {f : X → Y} (hf : Bijective f) (hφ : ∀ x, f (X.incl x) = Y.incl (φ x))
    (x y : X) : g'.proj (f x) = g'.proj (f y) ↔ g.proj x = g.proj y := by
  constructor
  · intro hxy
    obtain hxy | ⟨p, hp⟩ := (g'.proj_eq_iff _ _).1 hxy
    · rw [hf.1 hxy]
    have key (z : X) (b : Y.boundary) (hz : f z = Y.incl b) : z = X.incl (φ.symm b) :=
      hf.1 (by rw [hφ, hz, φ.apply_symm_apply])
    obtain ⟨hx, hy⟩ | ⟨hx, hy⟩ := hp
    all_goals
      rw [key _ _ hx, key _ _ hy, ← h.proj_eq_iff, φ.apply_symm_apply, φ.apply_symm_apply, ← hx,
        ← hy, hxy]
  · intro hxy
    obtain rfl | ⟨p, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (g.proj_eq_iff _ _).1 hxy
    · rfl
    all_goals rwa [hφ, hφ, h.proj_eq_iff]

theorem descend_proj {f : X → Y} (hf : Bijective f) (hφ : ∀ x, f (X.incl x) = Y.incl (φ x))
    (x : X) : descend g g' f (g.proj x) = g'.proj (f x) :=
  (h.proj_apply_eq_iff hf hφ _ _).2 (surjInv_eq g.proj_surjective _)

theorem bijective_descend {f : X → Y} (hf : Bijective f)
    (hφ : ∀ x, f (X.incl x) = Y.incl (φ x)) : Bijective (descend g g' f) := by
  refine ⟨g.proj_surjective.forall₂.2 fun x y hxy => ?_, g'.proj_surjective.forall.2 fun y => ?_⟩
  · rwa [h.descend_proj hf hφ, h.descend_proj hf hφ, h.proj_apply_eq_iff hf hφ] at hxy
  · obtain ⟨x, rfl⟩ := hf.2 y
    exact ⟨g.proj x, h.descend_proj hf hφ x⟩

theorem descend_incl {f : X → Y} (hf : Bijective f) (hφ : ∀ x, f (X.incl x) = Y.incl (φ x))
    (z : X'.boundary) : descend g g' f (X'.incl z) = Y'.incl (φ' z) := by
  obtain ⟨x, hx⟩ := g.proj_surjective (X'.incl z)
  obtain ⟨x, rfl⟩ := g.mem_range_incl_of_proj ⟨z, hx.symm⟩
  rw [← hx, h.descend_proj hf hφ, hφ, h.proj_eq x z hx]

theorem isPLFamily_descend {n : ℕ} {f : stdSimplex ℝ (Fin (n + 1)) → X → Y}
    (hb : ∀ t, Bijective (f t)) (hφ : ∀ t x, f t (X.incl x) = Y.incl (φ x)) (hf : IsPLFamily f) :
    IsPLFamily fun t => descend g g' (f t) := by
  refine isPL_of_comp_prodMap X.isCompact X.isLocallyCube g.isPL_proj g.proj_surjective ?_
  simp only [h.descend_proj (hb _) (hφ _)]
  exact g'.isPL_proj.comp hf

open homeoSimplices in
/-- The **gluing map** of the chains on homeomorphisms.  Gluings of `X` and `Y` that are compatible
turn each family of homeomorphisms from `X` to `Y` into one of homeomorphisms between the glued
manifolds.

See more: morrison-walker-blob-complex p.40 ; morrison-walker-blob-complex p.9 -/
def homeoChainsMap (K : Type w) [CommRing K] : homeoChains K X Y φ ⟶ homeoChains K X' Y' φ' :=
  let F : (homeoSimplices X Y φ : SSet) ⟶ homeoSimplices X' Y' φ' :=
    { app _ := TypeCat.ofHom fun σ => homeoSimplices.mk (fun t => descend g g' (eval σ t))
        (h.isPLFamily_descend (bijective_eval σ) (eval_incl σ) (isPLFamily_eval σ))
        (fun t => h.bijective_descend (bijective_eval σ t) (eval_incl σ t))
        (fun t => h.descend_incl (bijective_eval σ t) (eval_incl σ t))
      naturality _ _ _ := rfl }
  SSet.chainComplexMap (SSet.uliftFunctor.{w}.map F) _

end IsCompatible

end PLBlob.Gluing

end
