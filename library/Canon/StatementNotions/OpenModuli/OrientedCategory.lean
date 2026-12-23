/-
The differential graded category of chains of a category of oriented families of surfaces.
-/
import Canon.CategoryTheory.Linear.DGSymmetricMonoidal
import Canon.Lemmas.ChainFactorization.CellularUnion.Identifications
import Canon.Lemmas.StatementNotions.OpenModuli.CrossLaws

/-!
# Chains of a category enriched in oriented simplicial sets

The moduli spaces of surfaces with open boundaries, each with its determinant line, form a
symmetric monoidal category enriched in spaces with graded local systems.  `OrientedCategory` says
this for simplicial sets of oriented simplices; the chains with coefficients in the `d`-th power of
the lines are then a differential graded symmetric monoidal category.

## Main definitions

* `StatementNotions.OpenModuli.OpenBoundary`: the boundary types without closed boundaries.
* `StatementNotions.OpenModuli.OrientedCategory`: the enriched symmetric monoidal categories.
* `StatementNotions.OpenModuli.OrientedCategory.ChainCategory`: the category of chains.
-/

open CategoryTheory Simplicial ChainFactorization

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- A boundary type `(O, s, t)` without closed boundaries. -/
abbrev OpenBoundary (L : Type u) : Type u := {α : OpenClosedBoundary L // α.numClosed = 0}

/-- The union of two boundary types, the second numbered after the first. -/
abbrev OpenBoundary.union {L : Type u} (α β : OpenBoundary L) : OpenBoundary L :=
  ⟨α.1.union β.1, by
    show α.1.numClosed + β.1.numClosed = 0
    rw [α.2, β.2]⟩

/-- The boundary type with no boundaries. -/
abbrev OpenBoundary.empty (L : Type u) : OpenBoundary L := ⟨⟨0, 0, Fin.elim0, Fin.elim0⟩, rfl⟩

/-- A union with no boundaries on the left has the same boundaries. -/
def OpenBoundary.emptyUnion {L : Type u} (α : OpenBoundary L) :
    BoundaryIso ((OpenBoundary.empty L).union α).1 α.1 where
  closed := finCongr (Nat.zero_add _)
  intervals := finCongr (Nat.zero_add _)
  src_eq o := by
    induction o using Fin.addCases with
    | left i => exact i.elim0
    | right i => simp [OpenBoundary.union, OpenClosedBoundary.union, empty]; rfl
  tgt_eq o := by
    induction o using Fin.addCases with
    | left i => exact i.elim0
    | right i => simp [OpenBoundary.union, OpenClosedBoundary.union, empty]; rfl

/-- A symmetric monoidal category on the open boundary types, enriched in spaces with graded local
systems, such as the moduli spaces of open surfaces with their determinant lines.  Composition takes
the later morphism first.  The identifications of boundary types act by constant morphisms of degree
`0`, the strips; rebracketing and exchange of unions are strips.

See more: costello-tcft-calabi-yau p.19
See more: costello-tcft-calabi-yau p.20 -/
structure OrientedCategory (L : Type u) where
  /-- The morphisms. -/
  hom : OpenBoundary L → OpenBoundary L → OrientedSimplicialSet.{u}
  /-- The morphism of an identification. -/
  strip : ∀ {α β : OpenBoundary L} (n : ℕ), BoundaryIso α.1 β.1 → (hom α β).simplices _⦋n⦌
  /-- Composition. -/
  comp : ∀ α β γ : OpenBoundary L, OrientedPairing (hom β γ) (hom α β) (hom α γ)
  /-- The union of morphisms. -/
  union : ∀ α α' β β' : OpenBoundary L,
    OrientedPairing (hom α α') (hom β β') (hom (α.union β) (α'.union β'))
  map_strip : ∀ {α β : OpenBoundary L} {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (e : BoundaryIso α.1 β.1),
    (hom α β).simplices.map θ.op (strip n e) = strip m e
  degree_strip : ∀ {α β : OpenBoundary L} (n : ℕ) (e : BoundaryIso α.1 β.1),
    (hom α β).degree (strip n e) = 0
  comp_assoc : ∀ {α β γ δ : OpenBoundary L} (n : ℕ) (z : (hom γ δ).simplices _⦋n⦌)
    (y : (hom β γ).simplices _⦋n⦌) (x : (hom α β).simplices _⦋n⦌),
    (comp α β δ).toFun n ((comp β γ δ).toFun n z y) x =
      (comp α γ δ).toFun n z ((comp α β γ).toFun n y x)
  strip_comp : ∀ {α β : OpenBoundary L} (n : ℕ) (x : (hom α β).simplices _⦋n⦌),
    (comp α β β).toFun n (strip n (BoundaryIso.refl β.1)) x = x
  comp_strip : ∀ {α β : OpenBoundary L} (n : ℕ) (x : (hom α β).simplices _⦋n⦌),
    (comp α α β).toFun n x (strip n (BoundaryIso.refl α.1)) = x
  strip_trans : ∀ {α β γ : OpenBoundary L} (n : ℕ) (e : BoundaryIso α.1 β.1)
    (f : BoundaryIso β.1 γ.1), (comp α β γ).toFun n (strip n f) (strip n e) = strip n (e.trans f)
  union_strip : ∀ {α α' β β' : OpenBoundary L} (n : ℕ) (e : BoundaryIso α.1 α'.1)
    (f : BoundaryIso β.1 β'.1), (union α α' β β').toFun n (strip n e) (strip n f) =
      strip (α := α.union β) (β := α'.union β') n (e.union f)
  interchange : ∀ {α α' α'' β β' β'' : OpenBoundary L} (n : ℕ)
    (x' : (hom α' α'').simplices _⦋n⦌) (y' : (hom β' β'').simplices _⦋n⦌)
    (x : (hom α α').simplices _⦋n⦌) (y : (hom β β').simplices _⦋n⦌),
    (comp _ _ _).toFun n ((union α' α'' β' β'').toFun n x' y') ((union α α' β β').toFun n x y) =
      (hom (α.union β) (α''.union β'')).turn ((hom β' β'').degree y' * (hom α α').degree x)
        ((union α α'' β β'').toFun n ((comp α α' α'').toFun n x' x)
          ((comp β β' β'').toFun n y' y))
  union_assoc : ∀ {α α' β β' γ γ' : OpenBoundary L} (n : ℕ) (x : (hom α α').simplices _⦋n⦌)
    (y : (hom β β').simplices _⦋n⦌) (z : (hom γ γ').simplices _⦋n⦌),
    (comp ((α.union β).union γ) ((α'.union β').union γ') (α'.union (β'.union γ'))).toFun n
        (strip n (BoundaryIso.assoc α'.1 β'.1 γ'.1))
        ((union _ _ γ γ').toFun n ((union α α' β β').toFun n x y) z) =
      (comp ((α.union β).union γ) (α.union (β.union γ)) (α'.union (β'.union γ'))).toFun n
        ((union α α' _ _).toFun n x ((union β β' γ γ').toFun n y z))
        (strip n (BoundaryIso.assoc α.1 β.1 γ.1))
  union_swap : ∀ {α α' β β' : OpenBoundary L} (n : ℕ) (x : (hom α α').simplices _⦋n⦌)
    (y : (hom β β').simplices _⦋n⦌),
    (comp (α.union β) (α'.union β') (β'.union α')).toFun n
        (strip n (BoundaryIso.swap α'.1 β'.1)) ((union α α' β β').toFun n x y) =
      (hom (α.union β) (β'.union α')).turn ((hom α α').degree x * (hom β β').degree y)
        ((comp (α.union β) (β.union α) (β'.union α')).toFun n
          ((union β β' α α').toFun n y x) (strip n (BoundaryIso.swap α.1 β.1)))
  union_empty : ∀ {α β : OpenBoundary L} (n : ℕ) (x : (hom α β).simplices _⦋n⦌),
    (comp ((OpenBoundary.empty L).union α) ((OpenBoundary.empty L).union β) β).toFun n
        (strip n β.emptyUnion)
        ((union _ _ α β).toFun n (strip n (BoundaryIso.refl (OpenBoundary.empty L).1)) x) =
      (comp ((OpenBoundary.empty L).union α) α β).toFun n x (strip n α.emptyUnion)

namespace OrientedCategory

open OrientedSimplicialSet OrientedPairing

variable {L : Type u} (S : OrientedCategory L) {K : Type u} [CommRing K] {d : ℤ}
  {α β γ δ : OpenBoundary L}

variable (K d) in
/-- The chain of an identification. -/
def stripChain (e : BoundaryIso α.1 β.1) : (S.hom α β).Chains K d := chain K d (S.strip 0 e)

theorem comp_stripChain_left (e : BoundaryIso β.1 γ.1) {n : ℕ} (x : (S.hom α β).simplices _⦋n⦌) :
    (S.comp α β γ).cross K d (S.stripChain K d e) (chain K d x) =
      chain K d ((S.comp α β γ).toFun n (S.strip n e) x) := by
  rw [stripChain, cross_vertex_left _ _ (S.degree_strip 0 e) _
    (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0), S.map_strip]

theorem comp_stripChain_right {n : ℕ} (x : (S.hom β γ).simplices _⦋n⦌) (e : BoundaryIso α.1 β.1) :
    (S.comp α β γ).cross K d (chain K d x) (S.stripChain K d e) =
      chain K d ((S.comp α β γ).toFun n x (S.strip n e)) := by
  rw [stripChain, cross_vertex_right _ _ _ (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0), S.map_strip]

theorem comp_stripChain_stripChain (e : BoundaryIso α.1 β.1) (f : BoundaryIso β.1 γ.1) :
    (S.comp α β γ).cross K d (S.stripChain K d f) (S.stripChain K d e) =
      S.stripChain K d (e.trans f) :=
  (S.comp_stripChain_left f (S.strip 0 e)).trans (congrArg _ (S.strip_trans 0 e f))

theorem union_stripChain (e : BoundaryIso α.1 γ.1) (f : BoundaryIso β.1 δ.1) :
    (S.union α γ β δ).cross K d (S.stripChain K d e) (S.stripChain K d f) =
      S.stripChain (α := α.union β) (β := γ.union δ) K d (e.union f) := by
  refine (cross_vertex_left _ _ (S.degree_strip 0 e) _ (𝟙 _)).trans (congrArg _ ?_)
  rw [S.map_strip, S.union_strip]

theorem stripChain_mem (e : BoundaryIso α.1 β.1) :
    S.stripChain K d e ∈ (S.hom α β).ofDegree K d 0 := by
  have h := chain_mem (K := K) (d := d) (S.strip 0 e)
  rwa [S.degree_strip, Nat.cast_zero, mul_zero, add_zero] at h

theorem boundary_stripChain (e : BoundaryIso α.1 β.1) :
    OrientedSimplicialSet.boundary K d (S.hom α β) (S.stripChain K d e) = 0 :=
  boundary_chain_zero _

/-- Gluing an identification to the outgoing boundaries. -/
def after (α : OpenBoundary L) (e : BoundaryIso β.1 γ.1) : (S.hom α β).Hom (S.hom α γ) where
  toFun n x := (S.comp α β γ).toFun n (S.strip n e) x
  map_toFun θ x := by rw [(S.comp α β γ).map_toFun, S.map_strip]
  reverse_toFun n x := ((S.comp α β γ).reverse_right n _ _).symm
  degree_toFun n x := by rw [(S.comp α β γ).degree_toFun, S.degree_strip, zero_add]

/-- Gluing an identification to the incoming boundaries. -/
def before (e : BoundaryIso α.1 β.1) (γ : OpenBoundary L) : (S.hom β γ).Hom (S.hom α γ) where
  toFun n x := (S.comp α β γ).toFun n x (S.strip n e)
  map_toFun θ x := by rw [(S.comp α β γ).map_toFun, S.map_strip]
  reverse_toFun n x := ((S.comp α β γ).reverse_left n _ _).symm
  degree_toFun n x := by rw [(S.comp α β γ).degree_toFun, S.degree_strip, add_zero]

/-- The union with strips on the right. -/
def unionRight (α β γ : OpenBoundary L) :
    (S.hom α β).Hom (S.hom (α.union γ) (β.union γ)) where
  toFun n x := (S.union α β γ γ).toFun n x (S.strip n (BoundaryIso.refl γ.1))
  map_toFun θ x := by rw [(S.union α β γ γ).map_toFun, S.map_strip]
  reverse_toFun n x := ((S.union α β γ γ).reverse_left n _ _).symm
  degree_toFun n x := by rw [(S.union α β γ γ).degree_toFun, S.degree_strip, add_zero]

/-- The union with strips on the left. -/
def unionLeft (α β γ : OpenBoundary L) :
    (S.hom β γ).Hom (S.hom (α.union β) (α.union γ)) where
  toFun n x := (S.union α α β γ).toFun n (S.strip n (BoundaryIso.refl α.1)) x
  map_toFun θ x := by rw [(S.union α α β γ).map_toFun, S.map_strip]
  reverse_toFun n x := ((S.union α α β γ).reverse_right n _ _).symm
  degree_toFun n x := by rw [(S.union α α β γ).degree_toFun, S.degree_strip, zero_add]

theorem mapChains_after (e : BoundaryIso β.1 γ.1) (x : (S.hom α β).Chains K d) :
    (S.after α e).mapChains K d x = (S.comp α β γ).cross K d (S.stripChain K d e) x :=
  LinearMap.congr_fun (chains_ext fun x => by
    rw [comp_stripChain_left, Hom.mapChains_chain]
    rfl) x

theorem mapChains_before (e : BoundaryIso α.1 β.1) (x : (S.hom β γ).Chains K d) :
    (S.before e γ).mapChains K d x = (S.comp α β γ).cross K d x (S.stripChain K d e) :=
  LinearMap.congr_fun (g := ((S.comp α β γ).cross K d).flip _) (chains_ext fun x => by
    rw [LinearMap.flip_apply, comp_stripChain_right, Hom.mapChains_chain]
    rfl) x

theorem comp_cross_assoc (h : (S.hom γ δ).Chains K d) (g : (S.hom β γ).Chains K d)
    (f : (S.hom α β).Chains K d) :
    (S.comp α β δ).cross K d ((S.comp β γ δ).cross K d h g) f =
      (S.comp α γ δ).cross K d h ((S.comp α β γ).cross K d g f) :=
  cross_assoc _ _ _ _ (fun n z y x => S.comp_assoc n z y x) h g f

section Union

variable {α' α'' β' β'' γ' : OpenBoundary L}

/-- A union is the composite of its two parts, the first one later. -/
theorem comp_unionRight_unionLeft (f : (S.hom α α').Chains K d) (g : (S.hom β β').Chains K d) :
    (S.comp _ _ _).cross K d ((S.unionRight α α' β').mapChains K d f)
      ((S.unionLeft α β β').mapChains K d g) = (S.union α α' β β').cross K d f g := by
  have h := ((S.comp _ _ _).cross_compHom (K := K) (d := d) (S.unionRight α α' β')
    (S.unionLeft α β β') (Hom.refl _) f g).symm
  rw [Hom.mapChains_refl] at h
  refine h.trans (cross_congr (fun n a b => ?_) f g)
  refine (S.interchange n _ _ _ _).trans ?_
  rw [S.degree_strip, zero_mul, S.comp_strip, S.strip_comp]
  exact if_pos Even.zero

/-- A union is the composite of its two parts, the second one later, up to sign. -/
theorem comp_unionLeft_unionRight {p q : ℤ} {f : (S.hom α α').Chains K d}
    {g : (S.hom β β').Chains K d} (hf : f ∈ (S.hom α α').ofDegree K d p)
    (hg : g ∈ (S.hom β β').ofDegree K d q) :
    (S.comp _ _ _).cross K d ((S.unionLeft α' β β').mapChains K d g)
      ((S.unionRight α α' β).mapChains K d f) =
        (((p * q).negOnePow : ℤ) : K) • (S.union α α' β β').cross K d f g := by
  have h := ((S.comp _ _ _).cross_compHom (K := K) (d := d) (S.unionLeft α' β β')
    (S.unionRight α α' β) (Hom.refl _) g f).symm
  rw [Hom.mapChains_refl] at h
  refine h.trans (cross_comm _ (fun n a b => ?_) hf hg)
  refine (S.interchange n _ _ _ _).trans ?_
  rw [S.strip_comp, S.comp_strip, mul_comm]

theorem comp_unionRight (f' : (S.hom α' α'').Chains K d) (f : (S.hom α α').Chains K d) :
    (S.comp _ _ _).cross K d ((S.unionRight α' α'' β).mapChains K d f')
      ((S.unionRight α α' β).mapChains K d f) =
        (S.unionRight α α'' β).mapChains K d ((S.comp _ _ _).cross K d f' f) := by
  have h := ((S.comp _ _ _).cross_compHom (K := K) (d := d) (S.unionRight α' α'' β)
    (S.unionRight α α' β) (Hom.refl _) f' f).symm
  have h' := (S.comp α α' α'').cross_compHom (K := K) (d := d) (Hom.refl _) (Hom.refl _)
    (S.unionRight α α'' β) f' f
  rw [Hom.mapChains_refl] at h
  rw [Hom.mapChains_refl, Hom.mapChains_refl] at h'
  refine h.trans ((cross_congr (fun n a b => ?_) f' f).trans h')
  refine (S.interchange n _ _ _ _).trans ?_
  rw [S.degree_strip, zero_mul, S.comp_strip]
  exact if_pos Even.zero

theorem comp_unionLeft (g' : (S.hom β' β'').Chains K d) (g : (S.hom β β').Chains K d) :
    (S.comp _ _ _).cross K d ((S.unionLeft α β' β'').mapChains K d g')
      ((S.unionLeft α β β').mapChains K d g) =
        (S.unionLeft α β β'').mapChains K d ((S.comp _ _ _).cross K d g' g) := by
  have h := ((S.comp _ _ _).cross_compHom (K := K) (d := d) (S.unionLeft α β' β'')
    (S.unionLeft α β β') (Hom.refl _) g' g).symm
  have h' := (S.comp β β' β'').cross_compHom (K := K) (d := d) (Hom.refl _) (Hom.refl _)
    (S.unionLeft α β β'') g' g
  rw [Hom.mapChains_refl] at h
  rw [Hom.mapChains_refl, Hom.mapChains_refl] at h'
  refine h.trans ((cross_congr (fun n a b => ?_) g' g).trans h')
  refine (S.interchange n _ _ _ _).trans ?_
  rw [S.degree_strip, mul_zero, S.comp_strip]
  exact if_pos Even.zero

/-- Composites of unions are unions of composites, up to the sign of exchanging the two morphisms in
the middle. -/
theorem comp_union {p q : ℤ} {f : (S.hom α α').Chains K d} (f' : (S.hom α' α'').Chains K d)
    (g : (S.hom β β').Chains K d) {g' : (S.hom β' β'').Chains K d}
    (hf : f ∈ (S.hom α α').ofDegree K d p) (hg' : g' ∈ (S.hom β' β'').ofDegree K d q) :
    (S.comp _ _ _).cross K d ((S.union α' α'' β' β'').cross K d f' g')
      ((S.union α α' β β').cross K d f g) = (((p * q).negOnePow : ℤ) : K) •
        (S.union α α'' β β'').cross K d ((S.comp _ _ _).cross K d f' f)
          ((S.comp _ _ _).cross K d g' g) := by
  rw [← comp_unionRight_unionLeft, ← comp_unionRight_unionLeft, comp_cross_assoc,
    ← comp_cross_assoc _ ((S.unionLeft α' β' β'').mapChains K d g'),
    comp_unionLeft_unionRight _ hf hg', ← comp_unionRight_unionLeft, map_smul, LinearMap.smul_apply,
    map_smul, comp_cross_assoc, comp_unionLeft, ← comp_cross_assoc, comp_unionRight,
    comp_unionRight_unionLeft]

/-- A product of chains followed by a map of simplices. -/
theorem cross_map {X Y Z Z' : OrientedSimplicialSet.{u}} (P : OrientedPairing X Y Z) (χ : Z.Hom Z')
    (x : X.Chains K d) (y : Y.Chains K d) : χ.mapChains K d (P.cross K d x y) =
      (P.compHom (Hom.refl X) (Hom.refl Y) χ).cross K d x y := by
  rw [cross_compHom, Hom.mapChains_refl, Hom.mapChains_refl]

theorem comp_union_assoc (f : (S.hom α α').Chains K d) (g : (S.hom β β').Chains K d)
    (h : (S.hom γ γ').Chains K d) :
    (S.comp ((α.union β).union γ) ((α'.union β').union γ') (α'.union (β'.union γ'))).cross K d
        (S.stripChain K d (BoundaryIso.assoc α'.1 β'.1 γ'.1))
        ((S.union _ _ γ γ').cross K d ((S.union α α' β β').cross K d f g) h) =
      (S.comp ((α.union β).union γ) (α.union (β.union γ)) (α'.union (β'.union γ'))).cross K d
        ((S.union α α' _ _).cross K d f ((S.union β β' γ γ').cross K d g h))
        (S.stripChain K d (BoundaryIso.assoc α.1 β.1 γ.1)) := by
  rw [← mapChains_after, ← mapChains_before, cross_map, cross_map]
  exact cross_assoc _ _ _ _ (fun n x y z => S.union_assoc n x y z) f g h

theorem comp_union_swap {p q : ℤ} {f : (S.hom α α').Chains K d} {g : (S.hom β β').Chains K d}
    (hf : f ∈ (S.hom α α').ofDegree K d p) (hg : g ∈ (S.hom β β').ofDegree K d q) :
    (S.comp (α.union β) (α'.union β') (β'.union α')).cross K d
        (S.stripChain K d (BoundaryIso.swap α'.1 β'.1)) ((S.union α α' β β').cross K d f g) =
      (((p * q).negOnePow : ℤ) : K) •
        (S.comp (α.union β) (β.union α) (β'.union α')).cross K d
          ((S.union β β' α α').cross K d g f) (S.stripChain K d (BoundaryIso.swap α.1 β.1)) := by
  rw [← mapChains_after, ← mapChains_before, cross_map, cross_map, mul_comm]
  refine cross_comm _ (fun n a b => ?_) hg hf
  rw [mul_comm]
  exact S.union_swap n b a

theorem comp_union_empty (f : (S.hom α β).Chains K d) :
    (S.comp ((OpenBoundary.empty L).union α) ((OpenBoundary.empty L).union β) β).cross K d
        (S.stripChain K d β.emptyUnion)
        ((S.union _ _ α β).cross K d
          (S.stripChain K d (BoundaryIso.refl (OpenBoundary.empty L).1)) f) =
      (S.comp ((OpenBoundary.empty L).union α) α β).cross K d f
        (S.stripChain K d α.emptyUnion) := by
  rw [← mapChains_after, ← mapChains_before]
  refine LinearMap.congr_fun (f := (S.after _ β.emptyUnion).mapChains K d ∘ₗ
    (S.union _ _ α β).cross K d (S.stripChain K d _)) (chains_ext fun {n} x => ?_) f
  rw [LinearMap.comp_apply, stripChain, cross_vertex_left _ _ (S.degree_strip 0 _) _
    (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0), S.map_strip, Hom.mapChains_chain, Hom.mapChains_chain]
  exact congrArg _ (S.union_empty n x)

end Union

variable (K d) in
/-- An object `(O, s, t)` of the category of chains `C_*(M, E^d)` of an enriched category `(M, E)`:
a boundary type.  The enriched category, the ground ring and `d` only tell the categories of chains
apart.

See more: costello-tcft-calabi-yau p.18
Convention: only the objects, those without closed boundaries; the morphisms are given in `ChainCategory.category`, their grading and differential in `ChainCategory.chainDGCategory`, and disjoint union in `ChainCategory.disjointUnion`. -/
structure ChainCategory (S : OrientedCategory L) (K : Type u) (d : ℤ) : Type u where
  /-- The boundary type. -/
  boundary : OpenBoundary L

namespace ChainCategory

variable {S}

/-- The category of chains `C_*(M, E^d)`: the morphisms are the chains on the spaces of morphisms of
`M` with coefficients in the `d`-th power of the lines, and they are composed by the product of
chains followed by the composition of `M`.

See more: costello-tcft-calabi-yau p.20 -/
instance category : Category.{u} (ChainCategory S K d) where
  Hom X Y := (S.hom X.boundary Y.boundary).Chains K d
  id X := S.stripChain K d (BoundaryIso.refl X.boundary.1)
  comp f g := (S.comp _ _ _).cross K d g f
  id_comp f := by
    refine LinearMap.congr_fun (f := ((S.comp _ _ _).cross K d).flip (S.stripChain K d _))
      (g := LinearMap.id) (chains_ext fun x => ?_) f
    rw [LinearMap.flip_apply, comp_stripChain_right, S.comp_strip, LinearMap.id_apply]
  comp_id f := by
    refine LinearMap.congr_fun (f := (S.comp _ _ _).cross K d (S.stripChain K d _))
      (g := LinearMap.id) (chains_ext fun x => ?_) f
    rw [comp_stripChain_left, S.strip_comp, LinearMap.id_apply]
  assoc f g h := (cross_assoc (P := S.comp _ _ _) _ _ _
    (fun n z y x => S.comp_assoc n z y x) h g f).symm

instance : Preadditive (ChainCategory S K d) where
  homGroup X Y := inferInstanceAs (AddCommGroup ((S.hom X.boundary Y.boundary).Chains K d))
  add_comp _ _ _ f f' g := ((S.comp _ _ _).cross K d g).map_add f f'
  comp_add _ _ _ f g g' := LinearMap.congr_fun (((S.comp _ _ _).cross K d).map_add g g') f

instance : Linear K (ChainCategory S K d) where
  homModule X Y := inferInstanceAs (Module K ((S.hom X.boundary Y.boundary).Chains K d))
  smul_comp _ _ _ r f g := ((S.comp _ _ _).cross K d g).map_smul r f
  comp_smul _ _ _ f r g := LinearMap.congr_fun (((S.comp _ _ _).cross K d).map_smul r g) f

/-- The category of chains as a differential graded category: a family of dimension `n` whose lines
have degree `e` has degree `n + d e`, and the differential is the boundary of chains.

See more: costello-tcft-calabi-yau p.20
Convention: composition is written with the first morphism first, so `d (f ≫ g) = f ≫ d g + (-1)^|g| d f ≫ g`. -/
instance chainDGCategory : ChainDGCategory K (ChainCategory S K d) where
  homDeg X Y n := (S.hom X.boundary Y.boundary).ofDegree K d n
  decomposition X Y :=
    inferInstanceAs (DirectSum.Decomposition ((S.hom X.boundary Y.boundary).ofDegree K d))
  d X Y := OrientedSimplicialSet.boundary K d (S.hom X.boundary Y.boundary)
  d_mem := boundary_mem
  d_d := boundary_boundary
  id_mem X := by
    have h := chain_mem (K := K) (d := d) (S.strip 0 (BoundaryIso.refl X.boundary.1))
    rwa [S.degree_strip, Nat.cast_zero, mul_zero, add_zero] at h
  comp_mem hf hg := by
    rw [add_comm]
    exact cross_mem _ hg hf
  d_comp f g hg := by
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K]
    exact boundary_cross _ hg f

end ChainCategory

end OrientedCategory

end StatementNotions.OpenModuli

end
