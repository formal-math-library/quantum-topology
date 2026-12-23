/-
Tests for prime decompositions of 3-manifolds.
-/
import Canon.Published3.Manifold3.PrimeDecomposition
import Canon.TopManifold.PrimeDecomposition.Sanity
import Canon.Manifold.Orientation.Sum
import Canon.Manifold3.Irreducible.Sanity
import Canon.Lemmas.TopManifold.OpenEmbedding
import Canon.Lemmas.Topology.Separating

/-!
# Tests for prime decompositions of 3-manifolds

* Uniqueness: the 3-sphere has no summands (`summands_of_sphere`, `numbers_of_sphere`), and a prime
  manifold other than the sphere has one, itself (`exists_summands_of_isPrime`,
  `divisor_of_isPrime`).
* Existence: a connected sum of primes other than the sphere has these summands
  (`exists_summands_eq`, `exists_divisor_of_isConnectedSum`), and a disjoint union has those of its
  parts (`exists_of_components`).  Conversely the numbers are sums over the components
  (`exists_divisor_eq_finsum`).
* The number of a prime only depends on its oriented homeomorphism type (`divisor_congr`), is zero
  for the sphere (`divisor_eq_zero_of_sphere`) and nonzero for finitely many primes only
  (`exists_finset_divisor_ne_zero`).
* The summands `S¹ × S²`: their number is a value of the divisor (`circleSphereNumber_eq_divisor`),
  one for `S¹ × S²` (`circleSphereNumber_of_homeomorph`), two for two copies of it
  (`exists_circleSphereNumber_eq_two`) and zero for irreducible manifolds
  (`circleSphereNumber_of_isIrreducible`).
* Euclidean space minus a point has a prime summand twice (`exists_connected_divisor_eq_two`) and is
  no summand of itself (`exists_forall_two_le_length`).
-/

namespace Published3.Manifold3.PrimeDecomposition

open Set Topology Metric TopManifold DoubleModels
open scoped Manifold

/-- The 3-sphere. -/
abbrev ThreeSphere : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The product `S¹ × S²` of a circle and a 2-sphere. -/
abbrev CircleSphere : Type := Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

section Connected

variable {n : ℕ} [NeZero n] {A B P : OrientedManifold.{0} n}

/-- The first summand of a connected connected sum is connected. -/
theorem connectedSpace_left [ConnectedSpace P.carrier] (h : IsConnectedSum A B P) :
    ConnectedSpace A.carrier := by
  obtain ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, -, -, h7, h8, h9⟩ := h
  have := A.t2Space
  have := B.t2Space
  have hinj : InjOn j₁ {i₁ 0}ᶜ := injOn_iff_injective.2 h3.injective
  have hx : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin n)) ≠ 0 := by simp
  have hopen : ∀ {X : Type} [TopologicalSpace X] {U V : Set X} {j : X → P.carrier},
      IsOpenEmbedding (V.domRestrict j) → IsOpen U → U ⊆ V → IsOpen (j '' U) := by
    intro X _ U V j hj hU hUV
    have e : j '' U = V.domRestrict j '' (Subtype.val ⁻¹' U) := by
      ext y
      exact ⟨fun ⟨z, hz, e⟩ => ⟨⟨z, hUV hz⟩, hz, e⟩, fun ⟨z, hz, e⟩ => ⟨z, hz, e⟩⟩
    rw [e]
    exact hj.isOpenMap _ (hU.preimage continuous_subtype_val)
  have key : ∀ V : Set A.carrier, IsClopen V → i₁ 0 ∉ V → V = ∅ := by
    intro V hV h0
    have hi : ∀ x, i₁ x ∉ V := fun x hxV => by
      rcases isClopen_iff.1 (hV.preimage h1.continuous) with h | h
      · exact (h ▸ hxV : x ∈ (∅ : Set _))
      · exact h0 (h.ge (mem_univ (0 : EuclideanSpace ℝ (Fin n))))
    have hV0 : V ⊆ {i₁ 0}ᶜ := fun v hv e => h0 (e ▸ hv)
    have hW : IsClopen (j₁ '' V) := by
      refine ⟨⟨?_⟩, hopen h3 hV.isOpen hV0⟩
      have e : (j₁ '' V)ᶜ = j₁ '' (Vᶜ ∩ {i₁ 0}ᶜ) ∪ j₂ '' {i₂ 0}ᶜ := by
        ext y
        constructor
        · intro hy
          rcases h7.ge (mem_univ y) with ⟨a, ha, rfl⟩ | hy'
          · exact Or.inl ⟨a, ⟨fun hv => hy ⟨a, hv, rfl⟩, ha⟩, rfl⟩
          · exact Or.inr hy'
        · rintro (⟨a, ⟨ha, ha0⟩, rfl⟩ | hy) ⟨v, hv, e⟩
          · exact ha (hinj (hV0 hv) ha0 e ▸ hv)
          · obtain ⟨_, ⟨x, hx0, rfl⟩, e'⟩ := h8.le ⟨⟨v, hV0 hv, e⟩, hy⟩
            refine hi x (hinj (fun h => hx0 (h1.injective h)) (hV0 hv) (e'.trans e.symm) ▸ hv)
      rw [e]
      exact (hopen h3 (hV.compl.isOpen.inter isOpen_compl_singleton) inter_subset_right).union
        (hopen h4 isOpen_compl_singleton subset_rfl)
    rcases isClopen_iff.1 hW with h | h
    · exact image_eq_empty.1 h
    · obtain ⟨v, hv, e⟩ := h.ge (mem_univ (j₁ (i₁ (EuclideanSpace.single 0 1))))
      exact (hi _ (hinj (hV0 hv) (fun h => hx (h1.injective h)) e ▸ hv)).elim
  have : PreconnectedSpace A.carrier := preconnectedSpace_iff_clopen.2 fun s hs => by
    by_cases h0 : i₁ 0 ∈ s
    · exact Or.inr (compl_empty_iff.1 (key _ hs.compl fun h => h h0))
    · exact Or.inl (key _ hs h0)
  exact { toNonempty := ⟨i₁ 0⟩ }

end Connected

section Reversal

variable {n : ℕ} {M N : OrientedManifold.{0} n}

/-- Two orientations of a space with connected interior are equal or opposite. -/
theorem orientation_eq_or_eq_neg {X : Type} [TopologicalSpace X] [T2Space X]
    [ConnectedSpace ↥(manifoldInterior n X)] (o o' : Orientation n X) :
    o = o' ∨ ∀ x, (o'.toFun x).val = -(o.toFun x).val := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty ↥(manifoldInterior n X))
  obtain ⟨e, he⟩ := exists_chart_of_orientation o x₀
  rcases localOrientation_int_eq_or_eq_neg e he (o.toFun x₀) (o'.toFun x₀) with h | h
  · exact Or.inl (orientation_eq_of_val_eq o o' h.symm)
  · obtain ⟨o₁, ho₁⟩ := exists_orientation_neg o
    obtain rfl := orientation_eq_of_val_eq o' o₁ (h.trans (ho₁ x₀).symm)
    exact Or.inr ho₁

/-- If some homeomorphism of `M` reverses the orientation, oriented manifolds homeomorphic to `M`
are so with their orientations. -/
theorem homeomorphic_of_not_preservesOn [ConnectedSpace ↥(manifoldInterior n M.carrier)]
    (f : M.carrier ≃ₜ N.carrier) (r : M.carrier ≃ₜ M.carrier)
    (hr : ¬ M.orientation.PreservesOn M.orientation r univ) : M.Homeomorphic N := by
  have := M.t2Space
  have := N.t2Space
  obtain ⟨o, ho⟩ := exists_orientation_preservesOn f.isOpenEmbedding N.orientation
  rcases orientation_eq_or_eq_neg M.orientation o with rfl | h
  · exact ⟨f, ho⟩
  · obtain ⟨o', ho'⟩ := exists_orientation_preservesOn r.isOpenEmbedding M.orientation
    rcases orientation_eq_or_eq_neg M.orientation o' with rfl | h'
    · exact (hr ho').elim
    · have k : M.orientation.PreservesOn o r univ := PreservesOn.neg ho' (val_eq_neg_symm h') h
      have k' : M.orientation.PreservesOn N.orientation (f ∘ r) univ :=
        PreservesOn.comp k ho isOpen_univ (mapsTo_univ _ _)
      exact ⟨r.trans f, k'⟩

/-- A homeomorphism which is a reflection in a chart does not preserve the orientation. -/
theorem not_preservesOn_of_reflect [NeZero n] {q : EuclideanSpace ℝ (Fin n) → M.carrier}
    (hq : IsOpenEmbedding q) {r : M.carrier → M.carrier} (h : ∀ x, r (q x) = q (reflect n x)) :
    ¬ M.orientation.PreservesOn M.orientation r univ := by
  have := M.t2Space
  intro hr
  obtain ⟨o, ho⟩ := exists_orientation_preservesOn hq M.orientation
  obtain ⟨o₁, ho₁⟩ := exists_orientation_neg o
  obtain ⟨m, hm⟩ := exists_orientation_neg M.orientation
  have a : o.PreservesOn M.orientation (r ∘ q) univ :=
    PreservesOn.comp ho hr isOpen_univ (mapsTo_univ _ _)
  have b : o.PreservesOn m (r ∘ q) univ := PreservesOn.congr
    (PreservesOn.comp (preservesOn_reflect ho₁) (PreservesOn.neg ho ho₁ hm) isOpen_univ
      (mapsTo_univ _ _)) fun x _ => (h x).symm
  obtain ⟨hy, e⟩ := PreservesOn.val_eq_val a b isOpen_univ
    ⟨0, by rw [manifoldInterior_euclideanSpace]; trivial⟩ trivial
  obtain ⟨φ, hφ⟩ := exists_chart_of_orientation M.orientation ⟨_, hy⟩
  exact neg_localOrientation_int_ne φ hφ (M.orientation.toFun ⟨_, hy⟩) ((hm _).symm.trans e.symm)

end Reversal

/-- A 3-manifold homeomorphic to `S¹ × S²` has connected interior. -/
theorem connectedSpace_interior {M : OrientedManifold.{0} 3} (e : M.carrier ≃ₜ CircleSphere) :
    ConnectedSpace ↥(manifoldInterior 3 M.carrier) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hb : boundary 3 M.carrier = ∅ := boundary_eq_empty_of_forall_exists_chart fun x => by
    obtain ⟨φ, hφ⟩ := exists_chart_prod (k := 1) (m := 2) (exists_chart_circle (e x).1)
      ⟨chartAt (EuclideanSpace ℝ (Fin 2)) (e x).2, mem_chart_source _ _⟩
    exact ⟨e.toOpenPartialHomeomorph.trans φ, ⟨mem_univ x, hφ⟩⟩
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  have : ConnectedSpace M.carrier := e.symm.surjective.connectedSpace e.symm.continuous
  rw [manifoldInterior_eq_compl_boundary, hb, compl_empty]
  exact Subtype.connectedSpace isConnected_univ

/-- Two oriented manifolds homeomorphic to `S¹ × S²` are so with their orientations: the conjugation
of the circle reverses them. -/
theorem homeomorphic_of_homeomorph_circle_prod_sphere {M N : OrientedManifold.{0} 3}
    (e : M.carrier ≃ₜ CircleSphere) (e' : N.carrier ≃ₜ CircleSphere) : M.Homeomorphic N := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have := connectedSpace_interior e
  let s : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × (Fin 2 → ℝ) := (EuclideanSpace.equiv (Fin 3) ℝ).trans
    (Fin.consEquivL ℝ fun _ : Fin 3 => ℝ).symm
  let t : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  let v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let g : ℝ × (Fin 2 → ℝ) → CircleSphere :=
    Prod.map Circle.arcMap (Manifold.sphereBall (n := 2) v ∘ t.symm)
  have hg : IsOpenEmbedding g := Circle.isOpenEmbedding_arcMap.prodMap
    ((isOpenEmbedding_sphereBall (n := 2) v).1.comp t.symm.toHomeomorph.isOpenEmbedding)
  let c : Circle ≃ₜ Circle := Homeomorph.inv Circle
  refine homeomorphic_of_not_preservesOn (e.trans e'.symm)
    ((e.trans (c.prodCongr (Homeomorph.refl _))).trans e.symm)
    (not_preservesOn_of_reflect (q := e.symm ∘ g ∘ s)
      (e.symm.isOpenEmbedding.comp (hg.comp s.toHomeomorph.isOpenEmbedding)) fun x => ?_)
  have h1 : (s (reflect 3 x)).1 = -(s x).1 := reflect_apply_zero 3 x
  have h2 : (s (reflect 3 x)).2 = (s x).2 :=
    funext fun i => reflect_apply_of_ne 3 x (Fin.succ_ne_zero i)
  have h3 : ∀ r : ℝ, Circle.arcMap (-r) = (Circle.arcMap r)⁻¹ := fun r => by
    rw [Circle.arcMap, Circle.arcMap, ← Circle.exp_neg, Homeomorph.unitBall_apply_coe,
      Homeomorph.unitBall_apply_coe, OpenPartialHomeomorph.univUnitBall_apply,
      OpenPartialHomeomorph.univUnitBall_apply, norm_neg, smul_neg]
  change e.symm ((c.prodCongr (Homeomorph.refl _)) (e (e.symm (g (s x))))) =
    e.symm (g (s (reflect 3 x)))
  rw [e.apply_symm_apply]
  refine congrArg e.symm (Prod.ext ?_ ?_)
  · exact (h3 _).symm.trans (congrArg Circle.arcMap h1.symm)
  · exact congrArg (Manifold.sphereBall (n := 2) v ∘ t.symm) h2.symm

variable {M N P Q : OrientedManifold.{0} 3}

/-- A 3-sphere is the sum of no list of primes other than the sphere but the empty one. -/
theorem eq_nil_of_isIteratedConnectedSum : ∀ {L : List (OrientedManifold.{0} 3)}
    {N : OrientedManifold.{0} 3}, (∀ P ∈ L, IsPrime P ∧ ¬ Nonempty (P.carrier ≃ₜ ThreeSphere)) →
      IsIteratedConnectedSum L N → Nonempty (N.carrier ≃ₜ ThreeSphere) → L = []
  | [], _, _, _, _ => rfl
  | [Q], _, hL, ⟨f, _⟩, ⟨e⟩ => ((hL Q List.mem_cons_self).2 ⟨f.trans e⟩).elim
  | Q :: Q' :: L, N, hL, ⟨K, hK, h⟩, ⟨e⟩ => by
    have hN := isPrime_sphere e
    have := hN.1
    have := connectedSpace_left (isConnectedSum_symm h)
    have hQ := hL Q List.mem_cons_self
    rcases hN.2 Q K hQ.1.1 this h with h' | h'
    · exact (hQ.2 h').elim
    · exact absurd (eq_nil_of_isIteratedConnectedSum
        (fun P hP => hL P (List.mem_cons_of_mem _ hP)) hK h') (List.cons_ne_nil _ _)

/-- A prime manifold other than the sphere is the sum of one prime other than the sphere, itself. -/
theorem eq_singleton_of_isIteratedConnectedSum (hN : IsPrime N)
    (hS : ¬ Nonempty (N.carrier ≃ₜ ThreeSphere)) :
    ∀ {L : List (OrientedManifold.{0} 3)},
      (∀ P ∈ L, IsPrime P ∧ ¬ Nonempty (P.carrier ≃ₜ ThreeSphere)) →
        IsIteratedConnectedSum L N → ∃ Q, L = [Q] ∧ Q.Homeomorphic N
  | [], _, h => (hS h).elim
  | [Q], _, h => ⟨Q, rfl, h⟩
  | Q :: Q' :: L, hL, ⟨K, hK, h⟩ => by
    have := hN.1
    have := connectedSpace_left (isConnectedSum_symm h)
    have hQ := hL Q List.mem_cons_self
    rcases hN.2 Q K hQ.1.1 this h with h' | h'
    · exact (hQ.2 h').elim
    · exact absurd (eq_nil_of_isIteratedConnectedSum
        (fun P hP => hL P (List.mem_cons_of_mem _ hP)) hK h') (List.cons_ne_nil _ _)

/-- **Property.**  A connected manifold is the sum of the summands of its only component. -/
theorem isIteratedConnectedSum_summands [ConnectedSpace M.carrier] (D : PrimeDecomposition M)
    (c : ConnectedComponents M.carrier) : IsIteratedConnectedSum (D.summands c) M := by
  obtain ⟨N, f, hf, hr, ho, hs⟩ := D.isSum c
  have hsurj : Function.Surjective f := range_eq_univ.1 (hr.trans
    (eq_univ_of_forall fun x => Subsingleton.elim _ _))
  exact isIteratedConnectedSum_of_homeomorphic hs
    ⟨hf.isEmbedding.toHomeomorphOfSurjective hsurj, ho⟩

/-- **Value.**  The 3-sphere has no summands. -/
theorem summands_of_sphere (e : M.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (D : PrimeDecomposition M) (c : ConnectedComponents M.carrier) : D.summands c = [] :=
  have := (isPrime_sphere e).1
  eq_nil_of_isIteratedConnectedSum (D.isPrime c) (D.isIteratedConnectedSum_summands c) ⟨e⟩

/-- **Value.**  A prime manifold other than the sphere has one summand, itself. -/
theorem exists_summands_of_isPrime (hM : IsPrime M) (hS : ¬ Nonempty (M.carrier ≃ₜ ThreeSphere))
    (D : PrimeDecomposition M) (c : ConnectedComponents M.carrier) :
    ∃ Q, D.summands c = [Q] ∧ Q.Homeomorphic M :=
  have := hM.1
  eq_singleton_of_isIteratedConnectedSum hM hS (D.isPrime c) (D.isIteratedConnectedSum_summands c)

/-- **Non-example.**  Euclidean 3-space minus a point is not prime, and has no prime decomposition
with fewer than two summands. -/
theorem exists_forall_two_le_length : ∃ M : OrientedManifold.{0} 3,
    Nonempty (M.carrier ≃ₜ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      ∀ (D : PrimeDecomposition M) (c), 2 ≤ (D.summands c).length := by
  obtain ⟨M, ⟨e⟩, hM⟩ := exists_not_isPrime 3
  have : ConnectedSpace ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
    isConnected_iff_connectedSpace.1 <|
      isConnected_compl_singleton_of_one_lt_rank (by simp [← Module.finrank_eq_rank]) 0
  have : ConnectedSpace M.carrier := e.symm.surjective.connectedSpace e.symm.continuous
  refine ⟨M, ⟨e⟩, fun D c => ?_⟩
  have h := D.isIteratedConnectedSum_summands c
  have hp := D.isPrime c
  match hL : D.summands c with
  | [] =>
    rw [hL] at h
    obtain ⟨f⟩ := h
    exact (hM (isPrime_sphere f)).elim
  | [Q] =>
    rw [hL] at h hp
    exact (hM (isPrime_of_homeomorphic (hp Q List.mem_cons_self).1 h)).elim
  | _ :: _ :: _ => simp

/-- **Existence.**  If `M` is the disjoint union of connected manifolds `N i`, each a connected sum
of primes other than the sphere, then `M` has a prime decomposition with these summands. -/
theorem exists_of_components {ι : Type} (N : ι → OrientedManifold.{0} 3)
    (f : ∀ i, (N i).carrier → M.carrier) (hN : ∀ i, ConnectedSpace (N i).carrier)
    (hf : ∀ i, IsOpenEmbedding (f i))
    (ho : ∀ i, (N i).orientation.PreservesOn M.orientation (f i) univ)
    (hd : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
    (hc : ⋃ i, range (f i) = univ) (L : ι → List (OrientedManifold.{0} 3))
    (hL : ∀ i, ∀ P ∈ L i, IsPrime P ∧ ¬ Nonempty (P.carrier ≃ₜ ThreeSphere))
    (hs : ∀ i, IsIteratedConnectedSum (L i) (N i)) :
    ∃ (D : PrimeDecomposition M) (e : ι ≃ ConnectedComponents M.carrier),
      ∀ i, D.summands (e i) = L i := by
  have hclopen : ∀ i, IsClopen (range (f i)) := fun i => by
    refine ⟨⟨?_⟩, (hf i).isOpen_range⟩
    have e : (range (f i))ᶜ = ⋃ j : {j // j ≠ i}, range (f j) := by
      ext x
      constructor
      · intro hx
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hc.ge (mem_univ x))
        exact mem_iUnion.2 ⟨⟨j, fun h => hx (h ▸ hj)⟩, hj⟩
      · intro hx hx'
        obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        exact Set.disjoint_left.1 (hd j.2) hj hx'
    rw [e]
    exact isOpen_iUnion fun j => (hf j).isOpen_range
  have hcomp : ∀ i x, connectedComponent (f i x) = range (f i) := fun i x =>
    ((hclopen i).connectedComponent_subset (mem_range_self x)).antisymm
      ((isPreconnected_range (hf i).continuous).subset_connectedComponent (mem_range_self x))
  let x₀ : ∀ i, (N i).carrier := fun i => Classical.arbitrary _
  let e : ι → ConnectedComponents M.carrier := fun i => ConnectedComponents.mk (f i (x₀ i))
  have he : ∀ i, ConnectedComponents.mk ⁻¹' {e i} = range (f i) := fun i => by
    rw [← hcomp i (x₀ i)]
    exact connectedComponents_preimage_singleton
  have hbij : Function.Bijective e := by
    constructor
    · intro i j hij
      by_contra hne
      have h : range (f i) = range (f j) := by rw [← he i, ← he j, hij]
      exact Set.disjoint_left.1 (hd hne) (mem_range_self (x₀ i)) (h ▸ mem_range_self (x₀ i))
    · intro c
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hc.ge (mem_univ x))
      exact ⟨i, ((he i).ge hi).symm⟩
  let E := Equiv.ofBijective e hbij
  refine ⟨⟨fun c => L (E.symm c), fun c => hL _, fun c => ⟨N (E.symm c), f _, hf _, ?_, ho _,
    hs _⟩⟩, E, fun i => congrArg L (E.symm_apply_apply i)⟩
  rw [← he, show e (E.symm c) = c from E.apply_symm_apply c]

open scoped Classical in
/-- **Property.**  The number of the summands `P` only depends on the oriented homeomorphism type of
`P`. -/
theorem divisor_congr (D : PrimeDecomposition M) (h : P.Homeomorphic Q) :
    D.divisor P = D.divisor Q := by
  have e : ∀ R : OrientedManifold.{0} 3, R.Homeomorphic P ↔ R.Homeomorphic Q := fun R =>
    ⟨fun h' => homeomorphic_trans h' h, fun h' => homeomorphic_trans h' (homeomorphic_symm h)⟩
  simp only [divisor, e]

open scoped Classical in
/-- **Value.**  The 3-sphere is never a summand. -/
theorem divisor_eq_zero_of_sphere (D : PrimeDecomposition M) (e : P.carrier ≃ₜ ThreeSphere) :
    D.divisor P = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun c => List.countP_eq_zero.2 fun Q hQ h => ?_
  obtain ⟨f, -⟩ := of_decide_eq_true h
  exact (D.isPrime c Q hQ).2 ⟨f.trans e⟩

/-- **Value.**  The numbers of the 3-sphere are zero. -/
theorem numbers_of_sphere (e : M.carrier ≃ₜ ThreeSphere) (D : PrimeDecomposition M) :
    D.divisor P = 0 ∧ D.circleSphereNumber = 0 := by
  constructor <;>
  exact finsum_eq_zero_of_forall_eq_zero fun c => by rw [summands_of_sphere e D c]; rfl

open scoped Classical in
/-- In a connected manifold the sum over the components has one term. -/
theorem finsum_countP [ConnectedSpace M.carrier] (D : PrimeDecomposition M)
    (p : OrientedManifold.{0} 3 → Prop) {L : List (OrientedManifold.{0} 3)}
    (hL : ∀ c, D.summands c = L) :
    ∑ᶠ c, (D.summands c).countP p = L.countP p := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M.carrier)
  have : Unique (ConnectedComponents M.carrier) := ⟨⟨x⟩, fun _ => Subsingleton.elim _ _⟩
  rw [finsum_unique, hL]

open scoped Classical in
/-- **Value.**  A prime manifold other than the sphere is its own only summand. -/
theorem divisor_of_isPrime (hM : IsPrime M) (hS : ¬ Nonempty (M.carrier ≃ₜ ThreeSphere))
    (D : PrimeDecomposition M) : D.divisor P = if M.Homeomorphic P then 1 else 0 := by
  have := hM.1
  obtain ⟨x⟩ := hM.1.toNonempty
  obtain ⟨Q, hQ, h⟩ := D.exists_summands_of_isPrime hM hS x
  have e : Q.Homeomorphic P ↔ M.Homeomorphic P :=
    ⟨homeomorphic_trans (homeomorphic_symm h), homeomorphic_trans h⟩
  refine (finsum_countP D _ fun c =>
    (congrArg D.summands (Subsingleton.elim c x)).trans hQ).trans ?_
  simp [e]

open scoped Classical in
/-- **Property.**  The number `s` is the number of the summands `P` for every oriented manifold `P`
homeomorphic to `S¹ × S²`. -/
theorem circleSphereNumber_eq_divisor (D : PrimeDecomposition M) (e : P.carrier ≃ₜ CircleSphere) :
    D.circleSphereNumber = D.divisor P := by
  have h : ∀ R : OrientedManifold.{0} 3,
      Nonempty (R.carrier ≃ₜ CircleSphere) ↔ R.Homeomorphic P := fun R =>
    ⟨fun ⟨f⟩ => homeomorphic_of_homeomorph_circle_prod_sphere f e, fun ⟨f, _⟩ => ⟨f.trans e⟩⟩
  simp only [circleSphereNumber, divisor, h]

/-- An irreducible space is not the product of a circle and a 2-sphere. -/
theorem not_homeomorph_of_isIrreducible {X : Type} [TopologicalSpace X]
    (hX : Manifold3.IsIrreducible X) : ¬ Nonempty (X ≃ₜ CircleSphere) := by
  rintro ⟨e⟩
  have h : {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1} = sphere 0 1 := by
    ext x
    simp
  exact Manifold3.not_isIrreducible_circle_prod_sphere (hX.of_homeomorph
    (e.trans ((Homeomorph.refl Circle).prodCongr (Homeomorph.setCongr h).symm)))

/-- **Value.**  The product of a circle and a 2-sphere is one summand `S¹ × S²`. -/
theorem circleSphereNumber_of_homeomorph (e : M.carrier ≃ₜ CircleSphere)
    (D : PrimeDecomposition M) : D.circleSphereNumber = 1 := by
  have hS : ¬ Nonempty (M.carrier ≃ₜ ThreeSphere) := fun ⟨f⟩ => not_homeomorph_of_isIrreducible
    (fun _ hc => Manifold3.exists_ball_of_bicollar_sphere hc) ⟨f.symm.trans e⟩
  rw [D.circleSphereNumber_eq_divisor e,
    divisor_of_isPrime (isPrime_of_homeomorph_circle_prod_sphere e) hS,
    if_pos (homeomorphic_refl M)]

open scoped Classical in
/-- **Value.**  Irreducible connected manifolds have no summand `S¹ × S²`. -/
theorem circleSphereNumber_of_isIrreducible [ConnectedSpace M.carrier]
    (hM : Manifold3.IsIrreducible M.carrier) (D : PrimeDecomposition M) :
    D.circleSphereNumber = 0 := by
  by_cases hS : Nonempty (M.carrier ≃ₜ ThreeSphere)
  · exact (numbers_of_sphere (P := M) hS.some D).2
  · obtain ⟨P, ⟨e⟩, -⟩ := exists_isPrime_circle_prod_sphere
    rw [D.circleSphereNumber_eq_divisor e, divisor_of_isPrime (isPrime_of_isIrreducible hM) hS,
      if_neg]
    exact fun ⟨f, _⟩ => not_homeomorph_of_isIrreducible hM ⟨f.trans e⟩

/-- **Existence.**  A connected manifold which is the connected sum of a list of primes other than
the sphere has these summands. -/
theorem exists_summands_eq [ConnectedSpace M.carrier] {L : List (OrientedManifold.{0} 3)}
    (hL : ∀ P ∈ L, IsPrime P ∧ ¬ Nonempty (P.carrier ≃ₜ ThreeSphere))
    (h : IsIteratedConnectedSum L M) :
    ∃ D : PrimeDecomposition M, ∀ c, D.summands c = L :=
  have := M.t2Space
  ⟨⟨fun _ => L, fun _ => hL, fun _ => ⟨M, id, IsOpenEmbedding.id,
    range_id.trans (eq_univ_of_forall fun _ => Subsingleton.elim _ _).symm,
    preservesOn_id _ _, h⟩⟩, fun _ => rfl⟩

open scoped Classical in
/-- **Property.**  A connected connected sum of two primes other than the sphere has a decomposition
with these two summands. -/
theorem exists_divisor_of_isConnectedSum {A B : OrientedManifold.{0} 3} [ConnectedSpace M.carrier]
    (hA : IsPrime A ∧ ¬ Nonempty (A.carrier ≃ₜ ThreeSphere))
    (hB : IsPrime B ∧ ¬ Nonempty (B.carrier ≃ₜ ThreeSphere))
    (h : IsConnectedSum A B M) : ∃ D : PrimeDecomposition M, ∀ P, D.divisor P =
      (if A.Homeomorphic P then 1 else 0) + if B.Homeomorphic P then 1 else 0 := by
  have hL : ∀ P ∈ [A, B], IsPrime P ∧ ¬ Nonempty (P.carrier ≃ₜ ThreeSphere) := fun P hP => by
    rcases List.mem_pair.1 hP with rfl | rfl
    exacts [hA, hB]
  obtain ⟨D, hD⟩ := exists_summands_eq hL (isIteratedConnectedSum_pair.2 h)
  refine ⟨D, fun P => (finsum_countP D _ hD).trans ?_⟩
  simp [List.countP_cons, add_comm]

/-- Oriented manifolds homeomorphic to Euclidean space are so with their orientations. -/
theorem homeomorphic_of_homeomorph_euclideanSpace {A B : OrientedManifold.{0} 3}
    (a : A.carrier ≃ₜ EuclideanSpace ℝ (Fin 3)) (b : B.carrier ≃ₜ EuclideanSpace ℝ (Fin 3)) :
    A.Homeomorphic B := by
  have hb : boundary 3 A.carrier = ∅ := boundary_eq_empty_of_forall_exists_chart fun x =>
    ⟨a.toOpenPartialHomeomorph, mem_univ x⟩
  have : ConnectedSpace A.carrier := a.symm.surjective.connectedSpace a.symm.continuous
  have : ConnectedSpace ↥(manifoldInterior 3 A.carrier) := by
    rw [manifoldInterior_eq_compl_boundary, hb, compl_empty]
    exact Subtype.connectedSpace isConnected_univ
  refine homeomorphic_of_not_preservesOn (a.trans b.symm)
    ((a.trans (reflectHomeomorph 3)).trans a.symm)
    (not_preservesOn_of_reflect a.symm.isOpenEmbedding fun x => ?_)
  change a.symm (reflect 3 (a (a.symm x))) = _
  rw [a.apply_symm_apply]

/-- **Example.**  Euclidean 3-space minus a point, the sum of two Euclidean spaces, is a connected
manifold with a prime occurring twice. -/
theorem exists_connected_divisor_eq_two :
    ∃ (M P : OrientedManifold.{0} 3) (D : PrimeDecomposition M),
      ConnectedSpace M.carrier ∧ D.divisor P = 2 := by
  obtain ⟨A, B, M, ⟨a⟩, ⟨b⟩, ⟨m⟩, h⟩ := exists_isConnectedSum_punctured 3
  have : ConnectedSpace ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
    isConnected_iff_connectedSpace.1 <|
      isConnected_compl_singleton_of_one_lt_rank (by simp [← Module.finrank_eq_rank]) 0
  have : ConnectedSpace M.carrier := m.symm.surjective.connectedSpace m.symm.continuous
  obtain ⟨D, hD⟩ := exists_divisor_of_isConnectedSum
    ⟨isPrime_euclideanSpace a, not_homeomorph_sphere_of_homeomorph_euclideanSpace a⟩
    ⟨isPrime_euclideanSpace b, not_homeomorph_sphere_of_homeomorph_euclideanSpace b⟩ h
  refine ⟨M, A, D, this, ?_⟩
  rw [hD, if_pos (homeomorphic_refl A), if_pos (homeomorphic_of_homeomorph_euclideanSpace b a)]

/-- Two copies of `S¹ × S²` side by side have an orientation. -/
theorem nonempty_orientation_sum :
    Nonempty (TopManifold.Orientation 3 (CircleSphere ⊕ CircleSphere)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let o : Manifold.Orientation ((𝓡 1).prod (𝓡 2)) CircleSphere :=
    Surface.circleOrientation.prod (Manifold.sphereOrientation 2)
  have h := (Manifold.isOrientableB_iff_nonempty_orientation (I := (𝓡 1).prod (𝓡 2))
    (M := CircleSphere ⊕ CircleSphere)).1 ⟨o.sum o⟩
  rwa [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) = 3 by simp]
    at h

/-- **Example (a disconnected manifold).**  Two copies of `S¹ × S²` side by side have two summands
`S¹ × S²`. -/
theorem exists_circleSphereNumber_eq_two :
    ∃ (M : OrientedManifold.{0} 3) (D : PrimeDecomposition M),
      Nonempty (M.carrier ≃ₜ CircleSphere ⊕ CircleSphere) ∧ D.circleSphereNumber = 2 := by
  classical
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hS : IsTopologicalManifold 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    IsTopologicalManifold.of_chartedSpace_euclideanSpace
  have hX : IsTopologicalManifold 3 CircleSphere :=
    (hS.prod_one isTopologicalManifold_circle).of_homeomorph (Homeomorph.prodComm _ _)
  have hM : IsTopologicalManifold 3 (CircleSphere ⊕ CircleSphere) :=
    isTopologicalManifold_of_forall_exists_chart fun x => by
      rcases x with x | x
      · exact hX.exists_halfSpace_chart_apply IsOpenEmbedding.inl x
      · exact hX.exists_halfSpace_chart_apply IsOpenEmbedding.inr x
  obtain ⟨o⟩ := nonempty_orientation_sum
  let f : Bool → CircleSphere → CircleSphere ⊕ CircleSphere :=
    fun b => bif b then Sum.inl else Sum.inr
  have hf : ∀ b, IsOpenEmbedding (f b) := Bool.rec IsOpenEmbedding.inr IsOpenEmbedding.inl
  choose p hp using fun b => exists_orientation_preservesOn (hf b) o
  let X : Bool → OrientedManifold.{0} 3 := fun b => ⟨_, hX, p b⟩
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  have hXp : ∀ b, ∀ P ∈ [X b], IsPrime P ∧ ¬ Nonempty (P.carrier ≃ₜ ThreeSphere) := by
    intro b P hP
    obtain rfl := List.mem_singleton.1 hP
    exact ⟨isPrime_of_homeomorph_circle_prod_sphere (Homeomorph.refl _), fun ⟨e⟩ =>
      not_homeomorph_of_isIrreducible (fun _ hc => Manifold3.exists_ball_of_bicollar_sphere hc)
        ⟨e.symm⟩⟩
  obtain ⟨D, e, hD⟩ := exists_of_components (M := ⟨_, hM, o⟩) X f
    (fun b => inferInstanceAs (ConnectedSpace CircleSphere)) hf hp
    (by
      have h : Disjoint (range (Sum.inl : CircleSphere → CircleSphere ⊕ CircleSphere))
          (range Sum.inr) := isCompl_range_inl_range_inr.disjoint
      rintro (_ | _) (_ | _) hb
      exacts [(hb rfl).elim, h.symm, h, (hb rfl).elim])
    (eq_univ_of_forall fun x => mem_iUnion.2 (by
      rcases x with x | x
      exacts [⟨true, x, rfl⟩, ⟨false, x, rfl⟩]))
    (fun b => [X b]) hXp fun b => homeomorphic_refl _
  refine ⟨_, D, ⟨Homeomorph.refl _⟩, ?_⟩
  have h : ∀ b, Nonempty ((X b).carrier ≃ₜ CircleSphere) := fun b => ⟨Homeomorph.refl _⟩
  rw [circleSphereNumber, ← finsum_comp_equiv e, finsum_eq_sum_of_fintype]
  simp [hD, h]

/-- **Property (additivity over the components).**  The components of `M` have prime decompositions
whose numbers add up to those of `M`. -/
theorem exists_divisor_eq_finsum (D : PrimeDecomposition M) :
    ∃ (N : ConnectedComponents M.carrier → OrientedManifold.{0} 3)
      (f : ∀ c, (N c).carrier → M.carrier) (E : ∀ c, PrimeDecomposition (N c)),
      (∀ c, IsOpenEmbedding (f c) ∧ range (f c) = ConnectedComponents.mk ⁻¹' {c} ∧
        (N c).orientation.PreservesOn M.orientation (f c) univ) ∧
      (∀ P, D.divisor P = ∑ᶠ c, (E c).divisor P) ∧
        D.circleSphereNumber = ∑ᶠ c, (E c).circleSphereNumber := by
  choose N f hf hr ho hs using D.isSum
  have hN : ∀ c, ConnectedSpace (N c).carrier := fun c => by
    have h : IsConnected (range (f c)) := by
      rw [hr]
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      rw [connectedComponents_preimage_singleton]
      exact isConnected_connectedComponent
    have := isConnected_iff_connectedSpace.1 h
    let e := (hf c).isEmbedding.toHomeomorph
    exact e.symm.surjective.connectedSpace e.symm.continuous
  choose E hE using fun c => exists_summands_eq (D.isPrime c) (hs c)
  exact ⟨N, f, E, fun c => ⟨hf c, hr c, ho c⟩,
    fun P => finsum_congr fun c => (finsum_countP (E c) _ (hE c)).symm,
    finsum_congr fun c => (finsum_countP (E c) _ (hE c)).symm⟩

/-- **Property (finite support).**  If `M` has finitely many components, finitely many manifolds are
summands of it, up to oriented homeomorphism. -/
theorem exists_finset_divisor_ne_zero [Finite (ConnectedComponents M.carrier)]
    (D : PrimeDecomposition M) : ∃ L : List (OrientedManifold.{0} 3),
      ∀ P, D.divisor P ≠ 0 → ∃ Q ∈ L, Q.Homeomorphic P := by
  classical
  have := Fintype.ofFinite (ConnectedComponents M.carrier)
  refine ⟨Finset.univ.toList.flatMap D.summands, fun P hP => ?_⟩
  obtain ⟨c, hc⟩ := not_forall.1 fun h => hP (finsum_eq_zero_of_forall_eq_zero h)
  obtain ⟨Q, hQ, h⟩ := List.countP_pos_iff.1 (Nat.pos_of_ne_zero hc)
  exact ⟨Q, List.mem_flatMap.2 ⟨c, by simp, hQ⟩, of_decide_eq_true h⟩

end Published3.Manifold3.PrimeDecomposition
