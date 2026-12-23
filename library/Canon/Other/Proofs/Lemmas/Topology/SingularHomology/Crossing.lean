import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.DiscreteModel

/-!
# Crossings of the cuts of an open cover

For an open cover by two sets whose intersection maps to a discrete space of components, the
Mayer–Vietoris connecting map followed by the count of components counts how a first homology
class crosses the cuts. The count is natural, and it is injective when the two sets have no first
homology and the components are contractible.
-/

noncomputable section

open Set Finsupp

namespace Canon

variable {X Y ι κ : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace ι]
  [DiscreteTopology ι] [TopologicalSpace κ] [DiscreteTopology κ] {n : ℕ}
  {U V : Set X} {U' V' : Set Y}

/-- The map of intersections induced by a map carrying two sets into two others. -/
def interMap (f : C(X, Y)) (hU : MapsTo f U U') (hV : MapsTo f V V') :
    C(↥(U ∩ V), ↥(U' ∩ V')) :=
  ⟨fun x ↦ ⟨f x.1, hU x.2.1, hV x.2.2⟩, by fun_prop⟩

/-- Connecting pairs are carried along by maps of covers. -/
lemma IsConnectingPair.map (f : C(X, Y)) (hU : MapsTo f U U') (hV : MapsTo f V V')
    {z : reducedCycles X (n + 1)} {y : reducedCycles ↥(U ∩ V) n}
    (h : IsConnectingPair U V z y) :
    IsConnectingPair U' V' (reducedCyclesMap f (n + 1) z)
      (reducedCyclesMap (interMap f hU hV) n y) := by
  obtain ⟨a, ha, b, hb, ⟨w, hw⟩, hy⟩ := h
  refine ⟨_, pushChain_mem_chainsWithin f hU ha, _, pushChain_mem_chainsWithin f hV hb,
    ⟨pushChain f (n + 2) w, ?_⟩, ?_⟩
  · show _ = pushChain f (n + 1) z.1 - _
    rw [← pushChain_singularBoundary, hw, map_sub, map_add]
  · show pushChain _ n (pushChain _ n y.1) = _
    rw [← pushChain_singularBoundary, ← hy, ← pushChain_comp, ← pushChain_comp]
    rfl

variable (hUo : IsOpen U) (hVo : IsOpen V) (hc : U ∪ V = univ)

/-- The connecting map is natural in maps of covers. -/
theorem connectingMap_natural (hUo' : IsOpen U') (hVo' : IsOpen V') (hc' : U' ∪ V' = univ)
    (f : C(X, Y)) (hU : MapsTo f U U') (hV : MapsTo f V V') (x : ReducedHomology X (n + 1)) :
    connectingMap hUo' hVo' hc' n (reducedMap f (n + 1) x) =
      reducedMap (interMap f hU hV) n (connectingMap hUo hVo hc n x) := by
  obtain ⟨z, rfl⟩ := reducedClass_surjective x
  obtain ⟨y, hy⟩ := exists_isConnectingPair hUo hVo hc z
  rw [connectingMap_reducedClass hUo hVo hc hy, reducedMap_reducedClass, reducedMap_reducedClass,
    connectingMap_reducedClass hUo' hVo' hc' (IsConnectingPair.map f hU hV hy)]

/-- The count, by components of the intersection, of the crossings of a first homology class. -/
def crossingCount (c : C(↥(U ∩ V), ι)) : ReducedHomology X 1 →+ (ι →₀ ℤ) :=
  (componentCount c).comp (connectingMap hUo hVo hc 0)

/-- Maps of covers carry crossings to crossings. -/
theorem crossingCount_map (hUo' : IsOpen U') (hVo' : IsOpen V') (hc' : U' ∪ V' = univ)
    (c : C(↥(U ∩ V), ι)) (c' : C(↥(U' ∩ V'), κ)) (f : C(X, Y)) (hU : MapsTo f U U')
    (hV : MapsTo f V V') (g : C(ι, κ)) (hg : ∀ p, c' (interMap f hU hV p) = g (c p))
    (x : ReducedHomology X 1) :
    crossingCount hUo' hVo' hc' c' (reducedMap f 1 x) =
      mapDomain g (crossingCount hUo hVo hc c x) := by
  rw [crossingCount, AddMonoidHom.comp_apply,
    connectingMap_natural hUo hVo hc hUo' hVo' hc' f hU hV,
    componentCount_reducedMap, show c'.comp (interMap f hU hV) = g.comp c from ContinuousMap.ext hg,
    componentCount_comp]
  rfl

/-- The crossings determine a class when the two sets have no first homology and the components
of the intersection have contractible models. -/
theorem crossingCount_injective [Subsingleton (ReducedHomology U 1)]
    [Subsingleton (ReducedHomology V 1)] (c : C(↥(U ∩ V), ι))
    (hinj : Function.Injective (componentCount c)) :
    Function.Injective (crossingCount hUo hVo hc c) := by
  refine hinj.comp ((injective_iff_map_eq_zero _).2 fun x hx ↦ ?_)
  obtain ⟨u, v, rfl⟩ := exists_eq_add_of_connectingMap_eq_zero hUo hVo hc hx
  rw [Subsingleton.elim u 0, Subsingleton.elim v 0, map_zero, map_zero, add_zero]

/-- With no homology of the two sets in a degree above one and none of the intersection below it,
there is none in that degree. -/
theorem subsingleton_reducedHomology_of_cover {U V : Set X} (hUo : IsOpen U) (hVo : IsOpen V)
    (hc : U ∪ V = univ) [Subsingleton (ReducedHomology U (n + 1))]
    [Subsingleton (ReducedHomology V (n + 1))] [Subsingleton (ReducedHomology ↥(U ∩ V) n)] :
    Subsingleton (ReducedHomology X (n + 1)) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨u, v, rfl⟩ := exists_eq_add_of_connectingMap_eq_zero hUo hVo hc
    (Subsingleton.elim (connectingMap hUo hVo hc n x) 0)
  rw [Subsingleton.elim u 0, Subsingleton.elim v 0, map_zero, map_zero, add_zero]

end Canon
