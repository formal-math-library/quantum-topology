import Canon.Other.Proofs.TQFT.Extended.Relabelling
import Canon.Other.Proofs.TQFT.Extended.Relabelling.Basic

/-!
# Marked bordisms

The marked bordisms are those made of one arc over time for each point of the source, and a
marking is determined by the bordism. Identities, arcs over bijections, composites and disjoint
unions of marked bordisms are marked.

## Main definitions

* The markings of identities, arcs, composites and disjoint unions.
-/

open Set Filter Topology CategoryTheory
open scoped ContDiff

noncomputable section

namespace Canon

open SignedSubmanifold

universe u

variable {ε : Type u} [InvolutiveNeg ε] {X X' Y Y' Z Z' : BordismPoints ε}

namespace MooreBordism

/-- The collars of a relabelling are collars at larger lengths. -/
theorem Relabelling.exists_collar_reshape {M M₁ : MooreBordism X Y} {N : MooreBordism X' Y'}
    (φ : M.Relabelling N) (hM : M₁.toSubmanifold = M.toSubmanifold)
    (hle : M.length ≤ M₁.length) : ∃ δ > 0, ∀ p ∈ M₁.toSubmanifold.carrier,
      (p.1 < δ → φ.toFun p = (p.1, φ.source.toFun p.2)) ∧
        (M₁.length - δ < p.1 → φ.toFun p = (p.1, φ.target.toFun p.2)) := by
  obtain ⟨δ, hδ, h⟩ := φ.exists_collar
  refine ⟨δ, hδ, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := h p (hM ▸ hp)
  exact ⟨h1, fun hp' => h2 (by linarith)⟩

/-- The maps of a relabelling have its properties between bordisms with the same curves and
equal, no smaller, lengths. -/
theorem Relabelling.reshape_spec {M M₁ : MooreBordism X Y} {N N₁ : MooreBordism X' Y'}
    (φ : M.Relabelling N) (hM : M₁.toSubmanifold = M.toSubmanifold)
    (hN : N₁.toSubmanifold = N.toSubmanifold) (hl : M₁.length = N₁.length)
    (hle : M.length ≤ M₁.length) :
    IsSignedMap φ.toFun M₁.toSubmanifold N₁.toSubmanifold ∧
      IsSignedMap φ.invFun N₁.toSubmanifold M₁.toSubmanifold ∧
      LeftInvOn φ.invFun φ.toFun M₁.toSubmanifold.carrier ∧
      LeftInvOn φ.toFun φ.invFun N₁.toSubmanifold.carrier ∧
      (∀ p ∈ M₁.toSubmanifold.carrier, (φ.toFun p).1 = p.1) ∧
      M₁.length = N₁.length ∧
      ∃ δ > 0, ∀ p ∈ M₁.toSubmanifold.carrier,
        (p.1 < δ → φ.toFun p = (p.1, φ.source.toFun p.2)) ∧
          (M₁.length - δ < p.1 → φ.toFun p = (p.1, φ.target.toFun p.2)) :=
  ⟨hM.symm ▸ hN.symm ▸ φ.isSignedMap_toFun, hM.symm ▸ hN.symm ▸ φ.isSignedMap_invFun,
    hM.symm ▸ φ.left_inv, hN.symm ▸ φ.right_inv, hM.symm ▸ φ.fst_toFun, hl,
    φ.exists_collar_reshape hM hle⟩

/-- A relabelling read between bordisms with the same curves and equal, no smaller, lengths. -/
def Relabelling.reshape {M M₁ : MooreBordism X Y} {N N₁ : MooreBordism X' Y'}
    (φ : M.Relabelling N) (hM : M₁.toSubmanifold = M.toSubmanifold)
    (hN : N₁.toSubmanifold = N.toSubmanifold) (hl : M₁.length = N₁.length)
    (hle : M.length ≤ M₁.length) : M₁.Relabelling N₁ :=
  ⟨((φ.toFun, φ.invFun), φ.source, φ.target), φ.reshape_spec hM hN hl hle⟩

@[simp]
theorem Relabelling.reshape_toFun {M M₁ : MooreBordism X Y} {N N₁ : MooreBordism X' Y'}
    (φ : M.Relabelling N) (hM : M₁.toSubmanifold = M.toSubmanifold)
    (hN : N₁.toSubmanifold = N.toSubmanifold) (hl : M₁.length = N₁.length)
    (hle : M.length ≤ M₁.length) :
    (φ.reshape hM hN hl hle).toFun = φ.toFun :=
  rfl

@[simp]
theorem Relabelling.reshape_invFun {M M₁ : MooreBordism X Y} {N N₁ : MooreBordism X' Y'}
    (φ : M.Relabelling N) (hM : M₁.toSubmanifold = M.toSubmanifold)
    (hN : N₁.toSubmanifold = N.toSubmanifold) (hl : M₁.length = N₁.length)
    (hle : M.length ≤ M₁.length) :
    (φ.reshape hM hN hl hle).invFun = φ.invFun :=
  rfl

@[simp]
theorem Relabelling.reshape_source {M M₁ : MooreBordism X Y} {N N₁ : MooreBordism X' Y'}
    (φ : M.Relabelling N) (hM : M₁.toSubmanifold = M.toSubmanifold)
    (hN : N₁.toSubmanifold = N.toSubmanifold) (hl : M₁.length = N₁.length)
    (hle : M.length ≤ M₁.length) :
    (φ.reshape hM hN hl hle).source = φ.source :=
  rfl

@[simp]
theorem Relabelling.reshape_target {M M₁ : MooreBordism X Y} {N N₁ : MooreBordism X' Y'}
    (φ : M.Relabelling N) (hM : M₁.toSubmanifold = M.toSubmanifold)
    (hN : N₁.toSubmanifold = N.toSubmanifold) (hl : M₁.length = N₁.length)
    (hle : M.length ≤ M₁.length) :
    (φ.reshape hM hN hl hle).target = φ.target :=
  rfl

/-- A composite of two cylinders on `X` has the cylinder as its curve. -/
theorem idOfLength_comp_toSubmanifold (X : BordismPoints ε) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((idOfLength X a ha).comp (idOfLength X b hb)).toSubmanifold = X.toSubmanifold.cylinder := by
  obtain ⟨δ, hδ, hl, hr⟩ := (idOfLength X a ha).comp_agreeOn_left (idOfLength X b hb)
  refine SignedSubmanifold.eq_of_agreeOn_univ fun q _ => ?_
  rcases lt_or_ge q.1 (a + δ) with h | h
  · exact hl q ⟨show q.1 < a + δ from h, trivial⟩
  · have e := hr q ⟨show a - δ < q.1 by linarith, trivial⟩
    rwa [show (idOfLength X b hb).toSubmanifold.translate (idOfLength X a ha).length =
      X.toSubmanifold.cylinder from
        SignedSubmanifold.hasSign_translate_cylinder X.toSubmanifold a] at e

/-- The arcs of a marked bordism end at points of the target. -/
theorem mapsTo_endMap (K : MooreBordism X Y) [μ : Marking K] :
    MapsTo (endMap K) X.toSubmanifold.carrier Y.toSubmanifold.carrier :=
  μ.toRelabelling.target.isSignedMap_toFun.1

/-- Markings of bordisms with the same curve have the same map. -/
theorem Marking.eqOn {K K' : MooreBordism X Y} (μ : Marking K) (μ' : Marking K')
    (h : K.toSubmanifold = K'.toSubmanifold) :
    EqOn μ.toRelabelling.toFun μ'.toRelabelling.toFun X.toSubmanifold.cylinder.carrier := by
  rintro ⟨t, u⟩ ⟨-, hu⟩
  set φ := μ.toRelabelling
  set ψ := μ'.toRelabelling
  set c : ℝ → BordismAmbient := fun s => (ψ.invFun (φ.toFun (s, u))).2
  have hmem : ∀ s : ℝ, φ.toFun (s, u) ∈ K'.toSubmanifold.carrier := fun s =>
    h ▸ φ.isSignedMap_toFun.1 ⟨trivial, hu⟩
  have hc : Continuous c := by
    refine continuous_snd.comp (ψ.isSignedMap_invFun.2.1.continuousOn.comp_continuous ?_ hmem)
    exact φ.isSignedMap_toFun.2.1.continuousOn.comp_continuous (by fun_prop)
      fun s => ⟨trivial, hu⟩
  have hsub : (range c).Subsingleton :=
    X.finite_carrier.countable.isTotallyDisconnected _
      (range_subset_iff.2 fun s => (ψ.isSignedMap_invFun.1 (hmem s)).2) (isPreconnected_range hc)
  have hfst : ∀ s : ℝ, (ψ.invFun (φ.toFun (s, u))).1 = s := fun s => by
    rw [ψ.fst_invFun (hmem s), φ.fst_toFun (s, u) ⟨trivial, hu⟩]
  obtain ⟨δ, hδ, hφ⟩ := φ.exists_collar
  obtain ⟨δ', hδ', hψ⟩ := ψ.exists_collar
  have hm : ((-1, u) : ℝ × BordismAmbient) ∈ univ ×ˢ X.toSubmanifold.carrier := ⟨trivial, hu⟩
  have e : φ.toFun (-1, u) = ψ.toFun (-1, u) := by
    rw [(hφ _ hm).1 (show (-1 : ℝ) < δ by linarith),
      (hψ _ hm).1 (show (-1 : ℝ) < δ' by linarith), μ.source_eq hu, μ'.source_eq hu]
  have hc1 : c (-1) = u := by
    show (ψ.invFun (φ.toFun (-1, u))).2 = u
    rw [e, ψ.left_inv hm]
  have hpair : ψ.invFun (φ.toFun (t, u)) = (t, u) :=
    Prod.ext (hfst t) ((hsub ⟨t, rfl⟩ ⟨-1, rfl⟩).trans hc1)
  show φ.toFun (t, u) = ψ.toFun (t, u)
  conv_rhs => rw [← hpair, ψ.right_inv (hmem t)]

/-- Markings of bordisms with the same curve have the same map of ends. -/
theorem Marking.endMap_eqOn {K K' : MooreBordism X Y} (μ : Marking K) (μ' : Marking K')
    (h : K.toSubmanifold = K'.toSubmanifold) :
    EqOn (endMap K (μ := μ)) (endMap K' (μ := μ')) X.toSubmanifold.carrier := fun u hu => by
  obtain ⟨δ, hδ, hφ⟩ := μ.toRelabelling.exists_collar
  obtain ⟨δ', hδ', hψ⟩ := μ'.toRelabelling.exists_collar
  set T := max K.length K'.length
  have hm : ((T, u) : ℝ × BordismAmbient) ∈ univ ×ˢ X.toSubmanifold.carrier := ⟨trivial, hu⟩
  have e := μ.eqOn μ' h hm
  rw [(hφ _ hm).2 (show K.length - δ < T by linarith [le_max_left K.length K'.length]),
    (hψ _ hm).2 (show K'.length - δ' < T by linarith [le_max_right K.length K'.length])] at e
  exact congrArg Prod.snd e

/-- An identity bordism is marked by itself. -/
instance markingId (X : BordismPoints ε) : Marking (𝟙 X : X ⟶ X) where
  toRelabelling := Relabelling.refl (MooreBordism.id X)
  source_eq _ _ := rfl

/-- The arcs over a bijection are marked. -/
instance markingArcs (e : X.DiffeoRep X') : Marking (MooreBordism.arcs e) where
  toRelabelling := Relabelling.arcs e
  source_eq _ _ := rfl

/-- At the junction the second marking starts where the first ends. -/
theorem eqOn_junction (K : X ⟶ Y) (K' : Y ⟶ Z) [μ : Marking K] [ν : Marking K'] :
    EqOn μ.toRelabelling.target.toFun
      ((Relabelling.ofPoints μ.toRelabelling.target K'.length K'.length_nonneg).trans
        ν.toRelabelling).source.toFun X.toSubmanifold.carrier :=
  fun _ hu => (ν.source_eq (μ.toRelabelling.target.isSignedMap_toFun.1 hu)).symm

/-- A composite of marked bordisms is marked. -/
instance markingComp (K : X ⟶ Y) (K' : Y ⟶ Z) [μ : Marking K] [ν : Marking K'] :
    Marking (K ≫ K') where
  toRelabelling := (μ.toRelabelling.hcomp
      ((Relabelling.ofPoints μ.toRelabelling.target K'.length K'.length_nonneg).trans
        ν.toRelabelling) (eqOn_junction K K')).reshape
    (idOfLength_comp_toSubmanifold X _ _).symm rfl rfl le_rfl
  source_eq := μ.source_eq

/-- Markings side by side fix the points of the source. -/
theorem eqOn_source_disjUnion {K : X ⟶ Y} {K' : X' ⟶ Y'} (μ : Marking K) (ν : Marking K') :
    EqOn (μ.toRelabelling.source.disjUnion ν.toRelabelling.source).toFun _root_.id
      (X.disjUnion X').toSubmanifold.carrier := by
  rintro u (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
  · exact (Tagging.unionMap_left pointTags _ _ x).trans
      (congrArg pointTags.left.toFun (μ.source_eq hx))
  · exact (Tagging.unionMap_right pointTags _ _ x).trans
      (congrArg pointTags.right.toFun (ν.source_eq hx))

/-- A disjoint union of marked bordisms is marked. -/
instance markingDisjUnion (K : X ⟶ Y) (K' : X' ⟶ Y') [μ : Marking K] [ν : Marking K'] :
    Marking (BordismPoints.sumHom K K') where
  toRelabelling := (μ.toRelabelling.disjUnion ν.toRelabelling).reshape
    (pointTags.cylinder_union _ _) rfl rfl le_rfl
  source_eq := eqOn_source_disjUnion μ ν

/-- A marked bordism of larger length is marked. -/
instance markingWithLength (K : MooreBordism X Y) [μ : Marking K] (L : ℝ) (hL : K.length ≤ L) :
    Marking (K.withLength L hL) where
  toRelabelling := μ.toRelabelling.reshape rfl rfl rfl hL
  source_eq := μ.source_eq

/-- The map of an identity bordism. -/
theorem endMap_id (X : BordismPoints ε) : endMap (𝟙 X : X ⟶ X) = _root_.id := rfl

/-- The map of the arcs over a bijection. -/
theorem endMap_arcs (e : X.DiffeoRep X') : endMap (MooreBordism.arcs e) = e.toFun := rfl

/-- The map of a composite of marked bordisms. -/
theorem endMap_comp (K : X ⟶ Y) (K' : Y ⟶ Z) [Marking K] [Marking K'] :
    endMap (K ≫ K') = endMap K' ∘ endMap K := rfl

/-- The map of a disjoint union of marked bordisms. -/
theorem endMap_disjUnion (K : X ⟶ Y) (K' : X' ⟶ Y') [Marking K] [Marking K'] :
    endMap (BordismPoints.sumHom K K') = pointTags.unionMap (endMap K) (endMap K') := rfl

end MooreBordism

end Canon
