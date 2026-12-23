/-
Tests for `Canon.Published2.SurfaceMarking`.
-/
import Canon.AlgebraicGeometry.CharacterVariety.Basic.Sanity
import Canon.FundamentalGroup.FreeLoop.Sanity
import Canon.Lemmas.Checks.Surface.ClosedSurfaces
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Presentation
import Canon.Lemmas.Surface.FiniteOrderSimple.SimpleDichotomy
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Published2.SurfaceMarking
import Canon.Surface.SimpleElements.Sanity

/-!
# Tests for marked closed surfaces

* Every closed orientable smooth surface of genus at least two has a marking at every point, so
  there are marked surfaces of every genus `g ≥ 2`.
* A marked surface of genus `g` is the closed orientable surface of genus `g`; it is not a torus.
* The marking gives generators `a i`, `b i` of the fundamental group with the relation
  `⁅a 0, b 0⁆ ⋯ ⁅a (g - 1), b (g - 1)⁆ = 1`.
* A simple loop at the base point carries the class of the element which the marking sends to it.
* A simple closed curve carries exactly one class if it is not contractible, and none if it is.  Two
  simple closed curves carry the same class exactly when they are freely homotopic.  The inverse
  curve carries the inverse class.
* The classes which are carried are those of the simple elements of the fundamental group.  Every
  marked surface has such a class, and the square of a generator is none.
-/

namespace Published2.MarkedClosedSurface.Sanity

open FundamentalGroup Surface Topology
open scoped Manifold ContDiff commutatorElement

universe u

/-! ### Marked surfaces -/

/-- **Markings exist.**  Let `S` be a closed orientable smooth surface of genus `g ≥ 2` and `x` a
point of it.  Then `S` is the surface of some marked surface with the base point `x`. -/
theorem exists_marking (S : Type u) [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ} (hg : 2 ≤ g)
    (hS : IsOfType S g 0 0) (x : S) :
    ∃ (X : MarkedClosedSurface.{u} g) (e : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ X.carrier), e x = X.basePoint := by
  obtain ⟨e⟩ :=
    GarsideBaxter.HigherTeichmuller.nonempty_fundamentalGroup_mulEquiv_surfaceGroup hS x
  have := hS.compactSpace
  have := hS.connectedSpace
  exact ⟨{ two_le := hg, carrier := S, basePoint := x, marking := e.symm },
    Diffeomorph.refl _ _ _, rfl⟩

/-- There is a marked surface of genus `g` exactly when `g` is at least two. -/
theorem nonempty_iff (g : ℕ) : Nonempty (MarkedClosedSurface.{0} g) ↔ 2 ≤ g := by
  refine ⟨fun ⟨X⟩ => X.two_le, fun hg => ?_⟩
  have hS : IsOfType (standard g) g 0 0 := isOfType_of_homeomorph_standard (Homeomorph.refl _)
  have := hS.connectedSpace
  obtain ⟨x⟩ : Nonempty (standard g) := inferInstance
  obtain ⟨X, -⟩ := exists_marking (standard g) hg hS x
  exact ⟨X⟩

variable {g : ℕ}

/-- **A marked surface of genus `g` is the closed orientable surface of genus `g`.** -/
theorem isOfType (X : MarkedClosedSurface.{u} g) : IsOfType X.carrier g 0 0 := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) X.carrier
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨⟨b, k⟩, h, -⟩ := Checks.ClosedSurfaces.existsUnique_type X.carrier
  cases b with
  | true =>
    have h : IsOfType X.carrier k 0 0 := by simpa using h
    obtain ⟨e⟩ := GarsideBaxter.HigherTeichmuller.nonempty_fundamentalGroup_mulEquiv_surfaceGroup h
      X.basePoint
    exact IsSurfaceGroupSanity.genus_eq_of_mulEquiv (X.marking.trans e) ▸ h
  | false =>
    -- the abelianised group of a non-orientable surface has an element of order two
    have h : IsNonorientableOfGenus X.carrier k := by simpa using h
    obtain ⟨x, a, ha, hsq⟩ := h.exists_abelianization_sq_eq_one
    have hS : IsOfType (standard g) g 0 0 := isOfType_of_homeomorph_standard (Homeomorph.refl _)
    have := hS.connectedSpace
    obtain ⟨y⟩ : Nonempty (standard g) := inferInstance
    obtain ⟨e⟩ :=
      GarsideBaxter.HigherTeichmuller.nonempty_fundamentalGroup_mulEquiv_surfaceGroup hS y
    obtain ⟨f⟩ := hS.nonempty_addEquiv_abelianization_of_closed y
    let φ : FundamentalGroup X.carrier x ≃* FundamentalGroup (standard g) y :=
      (fundamentalGroupMulEquivOfPathConnected x X.basePoint).trans
        (X.marking.symm.trans e.symm)
    let ψ := φ.abelianizationCongr.toAdditive.trans f
    refine absurd (Additive.ofMul.injective (ψ.injective ?_)) ha
    have h2 : 2 • ψ (Additive.ofMul a) = 0 := by
      rw [← map_nsmul, ← ofMul_pow, hsq, ofMul_one, map_zero]
    rw [ofMul_one, map_zero]
    funext i
    simpa using congrFun h2 i

/-- No marked surface is a torus, although the group of the torus is `SurfaceGroup 1`. -/
theorem isEmpty_homeomorph_torus (X : MarkedClosedSurface.{u} g) :
    IsEmpty (X.carrier ≃ₜ Circle × Circle) := by
  refine ⟨fun e => ?_⟩
  have := ((isOfType X).of_homeomorph e).genus_unique isOfType_torus
  have := X.two_le
  omega

/-- Two marked surfaces of one genus are homeomorphic. -/
theorem nonempty_homeomorph (X Y : MarkedClosedSurface.{u} g) : Nonempty (X.carrier ≃ₜ Y.carrier) :=
  nonempty_homeomorph_of_isOfType (isOfType X) (isOfType Y)

/-- The marking is a standard system of generators of the fundamental group: the classes `a i`, `b
i` of the generators generate it, and the product of the commutators `⁅a i, b i⁆` is trivial. -/
theorem exists_generators (X : MarkedClosedSurface.{u} g) :
    ∃ a b : Fin g → FundamentalGroup X.carrier X.basePoint,
      (∀ i, X.marking (PresentedGroup.of (Sum.inl i)) = a i) ∧
      (∀ i, X.marking (PresentedGroup.of (Sum.inr i)) = b i) ∧
      Subgroup.closure (Set.range a ∪ Set.range b) = ⊤ ∧
      (List.ofFn fun i => ⁅a i, b i⁆).prod = 1 := by
  refine ⟨fun i => X.marking (PresentedGroup.of (Sum.inl i)),
    fun i => X.marking (PresentedGroup.of (Sum.inr i)), fun i => rfl, fun i => rfl, ?_, ?_⟩
  · have h : Set.range (fun i => X.marking (PresentedGroup.of (Sum.inl i))) ∪
        Set.range (fun i => X.marking (PresentedGroup.of (Sum.inr i))) =
        X.marking.toMonoidHom '' Set.range PresentedGroup.of := by
      rw [← Set.Sum.elim_range, ← Set.range_comp]
      exact congrArg Set.range (funext (Sum.rec (fun _ => rfl) fun _ => rfl))
    rw [h, ← MonoidHom.map_closure, PresentedGroup.closure_range_of, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.2 X.marking.surjective
  · let φ : FreeGroup (Fin g ⊕ Fin g) →* FundamentalGroup X.carrier X.basePoint :=
      X.marking.toMonoidHom.comp (PresentedGroup.mk {SurfaceGroup.relator g})
    have h : φ (SurfaceGroup.relator g) = 1 := by
      rw [MonoidHom.comp_apply, PresentedGroup.one_of_mem (Set.mem_singleton _), map_one]
    rw [SurfaceGroup.relator, map_list_prod, List.map_ofFn] at h
    rw [← h]
    refine congrArg (fun f => (List.ofFn f).prod) (funext fun i => ?_)
    exact (map_commutatorElement φ _ _).symm

/-! ### The classes of simple closed curves -/

variable {X : MarkedClosedSurface.{u} g} {γ γ' : C(Circle, X.carrier)}
  {c : ConjClasses (SurfaceGroup g)}

/-- A simple closed curve carries the class of `w` exactly when `w` is not trivial and the marking
sends `w` to the class of a loop which represents the curve. -/
theorem carries_mk_iff {w : SurfaceGroup g} :
    X.Carries γ (ConjClasses.mk w) ↔ IsEmbedding γ ∧ w ≠ 1 ∧ RepresentsLoop (X.marking w) γ := by
  have h1 : ConjClasses.mk w ≠ 1 ↔ w ≠ 1 := by
    rw [ConjClasses.one_eq_mk_one, Ne, ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left]
  refine ⟨fun h => ⟨h.isEmbedding, h1.1 h.ne_one, ?_⟩, fun ⟨hγ, hw, hr⟩ => ⟨hγ, h1.2 hw, ?_⟩⟩
  · exact h.carrier_eq.subset ConjClasses.mem_carrier_mk
  · ext v
    rw [ConjClasses.mem_carrier_iff_mk_eq, eq_comm, ConjClasses.mk_eq_mk_iff_isConj,
      Set.mem_ofPred_eq, hr.iff_isConj]
    exact ⟨X.marking.toMonoidHom.map_isConj, fun h => by
      simpa using X.marking.symm.toMonoidHom.map_isConj h⟩

/-- A simple loop at the base point, if it is not contractible, carries the class of the element
which the marking sends to the homotopy class of the loop. -/
theorem carries_of_loop {w : SurfaceGroup g} {p : Path X.basePoint X.basePoint}
    (hw : X.marking w = fromPath (.mk p))
    (hp : ∀ t : unitInterval, γ (Circle.exp (2 * Real.pi * t)) = p t)
    (hγ : IsEmbedding γ) (hn : ¬ γ.Nullhomotopic) : X.Carries γ (ConjClasses.mk w) := by
  have key {Y : Type u} [TopologicalSpace Y] {γ : C(Circle, Y)} {y : Y} {p : Path y y}
      (hp : ∀ t : unitInterval, γ (Circle.exp (2 * Real.pi * t)) = p t) :
      RepresentsLoop (fromPath (.mk p)) γ := by
    obtain rfl : γ 1 = y := by simpa using hp 0
    rw [show p = circleLoop γ from Path.ext (funext fun t => (hp t).symm)]
    exact representsLoop_circleClass γ
  refine carries_mk_iff.2 ⟨hγ, ?_, hw ▸ key hp⟩
  rintro rfl
  exact hn ((key hp).eq_one_iff_nullhomotopic.1 (hw.symm.trans (map_one _)))

/-- **The classes which simple closed curves carry are those of the simple elements** of the
fundamental group. -/
theorem exists_carries_mk_iff {w : SurfaceGroup g} :
    (∃ γ, X.Carries γ (ConjClasses.mk w)) ↔ IsSimpleElement (X.marking w) := by
  rw [SimpleElementSanity.isSimpleElement_iff_representsLoop, X.marking.map_ne_one_iff]
  simp only [carries_mk_iff]
  exact ⟨fun ⟨γ, h1, h2, h3⟩ => ⟨h2, γ, h1, h3⟩, fun ⟨h2, γ, h1, h3⟩ => ⟨γ, h1, h2, h3⟩⟩

/-- A simple closed curve which is not contractible carries exactly one class. -/
theorem existsUnique_carries (hγ : IsEmbedding γ) (hn : ¬ γ.Nullhomotopic) :
    ∃! c, X.Carries γ c := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) X.carrier
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨x, hx⟩ := FreeLoopSanity.exists_representsLoop_of_pathConnected X.basePoint γ
  obtain ⟨w, rfl⟩ := X.marking.surjective x
  refine ⟨ConjClasses.mk w, carries_mk_iff.2 ⟨hγ, ?_, hx⟩, fun c hc => ?_⟩
  · rintro rfl
    exact hn (hx.eq_one_iff_nullhomotopic.1 (map_one _))
  · exact (ConjClasses.mem_carrier_iff_mk_eq.1 (hc.carrier_eq.superset hx)).symm

/-- A contractible simple closed curve, for instance the boundary of a disc, carries no class. -/
theorem not_carries_of_nullhomotopic (hn : γ.Nullhomotopic) : ¬ X.Carries γ c := by
  obtain ⟨w, rfl⟩ := ConjClasses.exists_rep c
  intro h
  obtain ⟨-, hw, hr⟩ := carries_mk_iff.1 h
  exact hw ((map_eq_one_iff _ X.marking.injective).1 (hr.eq_one_iff_nullhomotopic.2 hn))

/-- A closed curve which is not simple carries no class. -/
theorem not_carries_of_apply_eq {z z' : Circle} (hz : z ≠ z') (h : γ z = γ z') : ¬ X.Carries γ c :=
  fun hc => hz (hc.isEmbedding.injective h)

/-- **Two simple closed curves carry one class exactly when they are freely homotopic.** -/
theorem carries_iff_homotopic (h : X.Carries γ c) (hγ' : IsEmbedding γ') :
    X.Carries γ' c ↔ γ.Homotopic γ' := by
  obtain ⟨w, rfl⟩ := ConjClasses.exists_rep c
  obtain ⟨-, hw, hr⟩ := carries_mk_iff.1 h
  exact ⟨fun h' => FreeLoopSanity.homotopic_of_representsLoop hr (carries_mk_iff.1 h').2.2,
    fun h' => carries_mk_iff.2 ⟨hγ', hw, hr.of_homotopic h'⟩⟩

/-- The curve run through backwards carries the class of the inverse. -/
theorem carries_inv {w : SurfaceGroup g} (h : X.Carries γ (ConjClasses.mk w)) :
    X.Carries (γ.comp ⟨fun z => z⁻¹, continuous_inv⟩) (ConjClasses.mk w⁻¹) := by
  obtain ⟨hγ, hw, hr⟩ := carries_mk_iff.1 h
  refine carries_mk_iff.2 ⟨hγ.comp (Homeomorph.inv Circle).isEmbedding, inv_ne_one.2 hw, ?_⟩
  rw [map_inv]
  exact hr.inv fun _ => rfl

/-- On every marked surface there is a simple closed curve which carries a class. -/
theorem exists_carries (X : MarkedClosedSurface.{u} g) : ∃ γ c, X.Carries γ c := by
  obtain ⟨x, a, ha⟩ :=
    (SimpleElementsSanity.exists_simpleElements_nonempty_iff_of_isOfType (isOfType X)).2
      (zero_lt_two.trans_le X.two_le)
  obtain ⟨hne, γ, hγ, hr⟩ := (SimpleElementSanity.isSimpleElement_iff_representsLoop a).1 ha
  obtain ⟨c, hc, -⟩ := existsUnique_carries hγ fun hn => hne (hr.eq_one_iff_nullhomotopic.2 hn)
  exact ⟨γ, c, hc⟩

/-- The square of a generator is neither seen by all homomorphisms to `ℤ/q`, nor conjugate to a
separating curve. -/
private theorem not_isDetectable_sq (i : Fin g ⊕ Fin g) : ¬ FiniteOrderSimple.IsDetectable
    ((PresentedGroup.of i : FiniteOrderSimple.SurfaceGroup g) ^ 2) := by
  rintro (h | ⟨α, w, k, hk, -, -, h⟩)
  · obtain ⟨f, hf⟩ := h 2 Nat.prime_two
    refine hf (Multiplicative.toAdd.injective ?_)
    rw [map_pow, toAdd_pow, toAdd_one, CharTwo.two_nsmul]
  · -- a separating curve is trivial in the homology modulo three
    let φ := FiniteOrderSimple.homologyClass g 3
    have h0 : φ (α (FiniteOrderSimple.sepWord hk)) = 1 := by
      rw [FiniteOrderSimple.sepWord, map_list_prod, map_list_prod]
      refine List.prod_eq_one fun x hx => ?_
      simp only [List.map_ofFn, List.mem_ofFn, Function.comp_apply] at hx
      obtain ⟨j, rfl⟩ := hx
      simp [FiniteOrderSimple.handleComm]
    have h1 : φ (PresentedGroup.of i ^ 2) = 1 := by
      rcases h with h | h <;> rw [h] <;> simp [h0]
    rw [map_pow, FiniteOrderSimple.homologyClass_of] at h1
    have h2 : (2 • 1 : ZMod 3) = 0 := by
      simpa only [toAdd_pow, toAdd_ofAdd, Pi.smul_apply, Pi.single_eq_same, toAdd_one,
        Pi.zero_apply] using congrFun (congrArg Multiplicative.toAdd h1) i
    exact absurd h2 (by decide)

/-- No simple closed curve carries the class of the square of a generator. -/
theorem not_carries_sq (i : Fin g ⊕ Fin g) :
    ¬ X.Carries γ (ConjClasses.mk (PresentedGroup.of i ^ 2)) := by
  intro h
  have hd := FiniteOrderSimple.isDetectable_of_isSimpleElement (isOfType X) X.marking.symm
    (exists_carries_mk_iff.1 ⟨γ, h⟩)
  exact not_isDetectable_sq i (X.marking.symm_apply_apply (PresentedGroup.of i ^ 2) ▸ hd)

end Published2.MarkedClosedSurface.Sanity
