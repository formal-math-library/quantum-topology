/-
Tests of the string group of a finite-dimensional real inner product space.
-/
import Canon.Topology.Homotopy.StringGroup
import Canon.Lemmas.StringGroup.PathComponents
import Canon.Lemmas.HomotopyGroup.Sphere
import Canon.AlgebraicTopology.Localization.NilpotentSpace

/-!
# Tests of string groups

* The induced map of homotopy groups: its value on a class, the identity, composites, maps with
  a continuous inverse, and in positive degrees the agreement with the library's induced
  homomorphism `HomotopyGroup.map`, so that it is multiplicative.
* Killing the third homotopy group: the identity map does so exactly when the third homotopy
  group is trivial, and the identity of the `3`-sphere does not.
* Consequences of `IsStringGroup V p`: the map of path components is onto and one-to-one, the
  groups `π_n` with `n ≥ 1`, `n ≠ 3` are isomorphic through the induced homomorphism, every map
  of the `3`-cube to the string group is null-homotopic relative to the boundary, and the string
  group is `3`-connected when `π_n(Spin(V))` is trivial for `n ≤ 2`.
* Examples and non-examples: the identity of `Spin(V)` is a string group exactly when
  `π_3(Spin(V))` is trivial; the projection of `Spin(V) × {1, -1}` never is; for `V = 0`, where
  `Spin(V) = {1, -1}`, the identity is a string group and the trivial group is not.
* The base point is harmless: for a string group both conditions hold at every base point. A
  topological group isomorphic to a string group is a string group, and more generally the
  notion is invariant under continuous homomorphisms over `Spin(V)` that induce bijections on
  all homotopy groups.
-/

namespace InnerProductSpace

open scoped Topology Topology.Homotopy

section InducedMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The induced map sends the class of a generalized loop `γ` to the class of `f ∘ γ`. -/
theorem inducedMap_mk (n : ℕ) (f : C(X, Y)) (x : X) (γ : Ω^ (Fin n) X x) :
    IsStringGroup.inducedMap n f x (Quotient.mk _ γ) = Quotient.mk _ (GenLoop.map f γ) :=
  rfl

/-- The identity map induces the identity of every homotopy group. -/
theorem inducedMap_id (n : ℕ) (x : X) (c : π_ n X x) :
    IsStringGroup.inducedMap n (ContinuousMap.id X) x c = c :=
  Quotient.inductionOn c fun γ => congrArg (Quotient.mk _) (GenLoop.map_id γ)

/-- In positive degrees the induced map is the homomorphism of homotopy groups
`HomotopyGroup.map` of the library. -/
theorem inducedMap_succ (n : ℕ) (f : C(X, Y)) (x : X) (c : π_ (n + 1) X x) :
    IsStringGroup.inducedMap (n + 1) f x c = HomotopyGroup.map f x n c :=
  Quotient.inductionOn c fun _ => rfl

/-- In positive degrees the induced map is multiplicative. -/
theorem inducedMap_mul (n : ℕ) (f : C(X, Y)) (x : X) (a b : π_ (n + 1) X x) :
    IsStringGroup.inducedMap (n + 1) f x (a * b) =
      IsStringGroup.inducedMap (n + 1) f x a * IsStringGroup.inducedMap (n + 1) f x b := by
  simp only [inducedMap_succ, map_mul]

/-- In degree zero the induced map sends the path component of a point `y` to the path component
of `f y`. -/
theorem inducedMap_zero_ofPoint (f : C(X, Y)) (x y : X) :
    IsStringGroup.inducedMap 0 f x (Quotient.mk _ (GenLoop.ofPoint x y)) =
      Quotient.mk _ (GenLoop.ofPoint (f x) (f y)) :=
  rfl

end InducedMap

section Functorial

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The map induced by a composite is the composite of the induced maps. -/
theorem inducedMap_comp (n : ℕ) (g : C(Y, Z)) (f : C(X, Y)) (x : X) (c : π_ n X x) :
    IsStringGroup.inducedMap n (g.comp f) x c =
      IsStringGroup.inducedMap n g (f x) (IsStringGroup.inducedMap n f x c) :=
  Quotient.inductionOn c fun _ => rfl

/-- A continuous map with a continuous inverse induces bijections of all homotopy groups. -/
theorem bijective_inducedMap_of_inverse (n : ℕ) (f : C(X, Y)) (g : C(Y, X))
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) (x : X) :
    Function.Bijective (IsStringGroup.inducedMap n f x) := by
  constructor
  · intro a b hab
    obtain ⟨γ, rfl⟩ := Quotient.exists_rep a
    obtain ⟨δ, rfl⟩ := Quotient.exists_rep b
    have h0 : (f.comp γ.1).HomotopicRel (f.comp δ.1) (Cube.boundary (Fin n)) :=
      Quotient.exact hab
    have h1 := h0.comp_continuousMap g
    have e1 : g.comp (f.comp γ.1) = γ.1 := ContinuousMap.ext fun t => hgf (γ t)
    have e2 : g.comp (f.comp δ.1) = δ.1 := ContinuousMap.ext fun t => hgf (δ t)
    rw [e1, e2] at h1
    exact Quotient.sound h1
  · intro b
    obtain ⟨δ, rfl⟩ := Quotient.exists_rep b
    refine ⟨Quotient.mk _ ⟨g.comp δ.1, fun y hy => ?_⟩,
      congrArg (Quotient.mk _) (GenLoop.ext _ _ fun t => hfg (δ t))⟩
    change g (δ y) = x
    rw [GenLoop.boundary δ y hy, hgf]

end Functorial

section KillsThirdHomotopyGroup

/-- The identity map kills the third homotopy group exactly when that group is trivial. -/
theorem killsThirdHomotopyGroup_id_iff {X : Type*} [TopologicalSpace X] (x : X) :
    IsStringGroup.KillsThirdHomotopyGroup (ContinuousMap.id X) x ↔ Subsingleton (π_ 3 X x) :=
  ⟨fun h => h.2, fun h => ⟨fun _ _ => GenLoop.bijective_quotientMap_id _ x, h⟩⟩

/-- The identity map of the `3`-sphere does not kill the third homotopy group: `π_3` of the
`3`-sphere is not trivial. -/
theorem not_killsThirdHomotopyGroup_id_sphere :
    ¬ IsStringGroup.KillsThirdHomotopyGroup
      (ContinuousMap.id (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (SphereCollapse.northPole 3) := fun h =>
  EuclideanSpace.not_subsingleton_homotopyGroup_sphere (k := 3) (by decide) h.2

end KillsThirdHomotopyGroup

section Consequences

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : Type*} [Group S] [TopologicalSpace S] [IsTopologicalGroup S] {p : S →ₜ* spin V}

/-- The two conditions of the definition, for every `V` and in particular for `dim V ≥ 5`: the
map induced by `p` on `π_n` at the identity elements is bijective for every `n ≠ 3`, and `π_3` of
the string group is trivial. -/
theorem isStringGroup_iff :
    IsStringGroup V p ↔
      (∀ n : ℕ, n ≠ 3 →
        Function.Bijective (IsStringGroup.inducedMap n (p : C(S, spin V)) 1)) ∧
      Subsingleton (π_ 3 S 1) :=
  Iff.rfl

/-- Path components, onto: every element of `Spin(V)` is joined by a path to the image of an
element of a string group. -/
theorem IsStringGroup.exists_joined (h : IsStringGroup V p) (x : spin V) :
    ∃ s : S, Joined (p s) x := by
  obtain ⟨c, hc⟩ := (h.1 0 (by decide)).2 (Quotient.mk _ (GenLoop.ofPoint _ x))
  obtain ⟨γ, rfl⟩ := Quotient.exists_rep c
  exact ⟨γ default, (GenLoop.homotopic_iff_joined_of_fin_zero _ _).1 (Quotient.exact hc)⟩

/-- Path components, one-to-one: two elements of a string group whose images in `Spin(V)` are
joined by a path are joined by a path. -/
theorem IsStringGroup.joined_of_joined (h : IsStringGroup V p) {s t : S}
    (hst : Joined (p s) (p t)) : Joined s t := by
  have hq : IsStringGroup.inducedMap 0 (p : C(S, spin V)) 1
      (Quotient.mk _ (GenLoop.ofPoint 1 s)) =
      IsStringGroup.inducedMap 0 (p : C(S, spin V)) 1
        (Quotient.mk _ (GenLoop.ofPoint 1 t)) :=
    Quotient.sound ((GenLoop.homotopic_iff_joined_of_fin_zero _ _).2 hst)
  exact (GenLoop.homotopic_iff_joined_of_fin_zero _ _).1
    (Quotient.exact ((h.1 0 (by decide)).1 hq))

/-- A string group of `V` is path connected exactly when `Spin(V)` is. -/
theorem IsStringGroup.pathConnectedSpace_iff (h : IsStringGroup V p) :
    PathConnectedSpace S ↔ PathConnectedSpace (spin V) := by
  constructor
  · intro hS
    refine ⟨⟨1⟩, fun x y => ?_⟩
    obtain ⟨s, hs⟩ := h.exists_joined x
    obtain ⟨t, ht⟩ := h.exists_joined y
    exact hs.symm.trans (((hS.joined s t).map (map_continuous p)).trans ht)
  · intro hK
    exact ⟨⟨1⟩, fun s t => h.joined_of_joined (hK.joined _ _)⟩

/-- In every positive degree other than `3` the homomorphism of homotopy groups induced by the
map of a string group to `Spin(V)` is bijective. -/
theorem IsStringGroup.bijective_map (h : IsStringGroup V p) {n : ℕ} (hn : n ≠ 2) :
    Function.Bijective (HomotopyGroup.map (p : C(S, spin V)) 1 n) := by
  have hb := h.1 (n + 1) (by omega)
  have he : IsStringGroup.inducedMap (n + 1) (p : C(S, spin V)) 1 =
      HomotopyGroup.map (p : C(S, spin V)) 1 n :=
    funext fun c => inducedMap_succ n _ 1 c
  rw [← he]
  exact hb

/-- In every positive degree other than `3` the homotopy groups of a string group of `V` and of
`Spin(V)`, at the identity elements, are isomorphic groups. -/
theorem IsStringGroup.nonempty_mulEquiv (h : IsStringGroup V p) {n : ℕ} (hn : n ≠ 2) :
    Nonempty (π_ (n + 1) S 1 ≃* π_ (n + 1) (spin V) 1) := by
  have h1 : (p : C(S, spin V)) 1 = 1 := map_one p
  have e : Nonempty (π_ (n + 1) S 1 ≃* π_ (n + 1) (spin V) ((p : C(S, spin V)) 1)) :=
    ⟨MulEquiv.ofBijective _ (h.bijective_map hn)⟩
  rw [h1] at e
  exact e

/-- In every degree other than `3` the homotopy group of a string group of `V` is trivial exactly
when that of `Spin(V)` is. -/
theorem IsStringGroup.subsingleton_homotopyGroup_iff (h : IsStringGroup V p) {n : ℕ}
    (hn : n ≠ 3) : Subsingleton (π_ n S 1) ↔ Subsingleton (π_ n (spin V) 1) := by
  have h1 : (p : C(S, spin V)) 1 = 1 := map_one p
  have e := (Equiv.ofBijective _ (h.1 n hn)).subsingleton_congr
  rw [h1] at e
  exact e

/-- Every map of the `3`-cube to a string group that sends the boundary to the identity element
is homotopic, relative to the boundary, to the constant map. -/
theorem IsStringGroup.homotopic_const (h : IsStringGroup V p) (γ : Ω^ (Fin 3) S 1) :
    GenLoop.Homotopic γ GenLoop.const :=
  HomotopyGroup.subsingleton_iff.1 h.2 γ

/-- When `π_n(Spin(V))` is trivial for `n ≤ 2`, a string group of `V` has trivial `π_n` for all
`n ≤ 3`: it is `3`-connected. -/
theorem IsStringGroup.subsingleton_homotopyGroup_of_le (h : IsStringGroup V p)
    (hK : ∀ n : ℕ, n ≤ 2 → Subsingleton (π_ n (spin V) 1)) {n : ℕ} (hn : n ≤ 3) :
    Subsingleton (π_ n S 1) := by
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · exact (h.subsingleton_homotopyGroup_iff (by omega)).2 (hK n (by omega))
  · have h4 : n = 3 := by omega
    subst h4
    exact h.2

end Consequences

section Examples

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

attribute [local instance] isTopologicalGroup_spin

/-- The identity of `Spin(V)` makes `Spin(V)` a string group of `V` exactly when `π_3(Spin(V))`
is trivial. -/
theorem isStringGroup_id_iff :
    IsStringGroup V (ContinuousMonoidHom.id (spin V)) ↔ Subsingleton (π_ 3 (spin V) 1) :=
  killsThirdHomotopyGroup_id_iff 1

/-- For every `V` the projection of `Spin(V) × {1, -1}` to `Spin(V)` is not a string group: the
elements `(1, 1)` and `(1, -1)` have the same image and are not joined by a path. -/
theorem not_isStringGroup_fst : ¬ IsStringGroup V (ContinuousMonoidHom.fst (spin V) ℤˣ) := by
  intro h
  have hj : Joined ((1 : spin V), (1 : ℤˣ)) (1, -1) := h.joined_of_joined (Joined.refl 1)
  obtain ⟨P⟩ := hj.map continuous_snd
  have h2 : (1 : ℤˣ) = -1 :=
    (isPreconnected_range P.continuous).subsingleton ⟨0, P.source⟩ ⟨1, P.target⟩
  exact absurd h2 (by decide)

/-- For `V = 0`, where `Spin(V) = {1, -1}`, the identity of `Spin(V)` is a string group of `V`. -/
theorem isStringGroup_id_of_subsingleton [Subsingleton V] :
    IsStringGroup V (ContinuousMonoidHom.id (spin V)) :=
  isStringGroup_id_iff.2 (subsingleton_homotopyGroup_spin (by decide) 1)

/-- For `V = 0` the trivial group is not a string group of `V`: the element `-1` of `Spin(V)` is
not joined to `1` by a path. -/
theorem not_isStringGroup_one_of_subsingleton [Subsingleton V] :
    ¬ IsStringGroup V (1 : PUnit →ₜ* spin V) := by
  intro h
  obtain ⟨s, hs⟩ := h.exists_joined ⟨-1, neg_one_mem_spin'⟩
  exact not_joined_spin hs

end Examples

section BasePoint

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : Type*} [Group S] [TopologicalSpace S] [IsTopologicalGroup S] {p : S →ₜ* spin V}

attribute [local instance] isTopologicalGroup_spin

/-- The base point is harmless, first condition: for a string group the induced map of homotopy
groups is bijective at every base point `s`, in every degree other than `3`. A generalized loop
at `s` is moved to the identity element by the translation by `s⁻¹`, which the homomorphism `p`
carries to the translation by `(p s)⁻¹`. -/
theorem IsStringGroup.bijective_inducedMap (h : IsStringGroup V p) {n : ℕ} (hn : n ≠ 3)
    (s : S) : Function.Bijective (IsStringGroup.inducedMap n (p : C(S, spin V)) s) := by
  have hp : ∀ (a : S) (g : C(Fin n → unitInterval, S)),
      (p : C(S, spin V)).comp ((ContinuousMap.mk _ (continuous_const_mul a)).comp g) =
        (ContinuousMap.mk _ (continuous_const_mul (p a))).comp ((p : C(S, spin V)).comp g) :=
    fun a g => ContinuousMap.ext fun t => map_mul p a (g t)
  constructor
  · intro a b hab
    obtain ⟨γ, rfl⟩ := Quotient.exists_rep a
    obtain ⟨δ, rfl⟩ := Quotient.exists_rep b
    have h0 : ((p : C(S, spin V)).comp γ.1).HomotopicRel ((p : C(S, spin V)).comp δ.1)
        (Cube.boundary (Fin n)) := Quotient.exact hab
    let γ' : Ω^ (Fin n) S 1 := ⟨(ContinuousMap.mk _ (continuous_const_mul s⁻¹)).comp γ.1,
      fun y hy => by
        change s⁻¹ * γ y = 1
        rw [GenLoop.boundary γ y hy, inv_mul_cancel]⟩
    let δ' : Ω^ (Fin n) S 1 := ⟨(ContinuousMap.mk _ (continuous_const_mul s⁻¹)).comp δ.1,
      fun y hy => by
        change s⁻¹ * δ y = 1
        rw [GenLoop.boundary δ y hy, inv_mul_cancel]⟩
    have h1 : GenLoop.Homotopic (GenLoop.map (p : C(S, spin V)) γ')
        (GenLoop.map (p : C(S, spin V)) δ') := by
      have h2 := h0.comp_continuousMap (ContinuousMap.mk _ (continuous_const_mul (p s⁻¹)))
      rw [← hp, ← hp] at h2
      exact h2
    have h3 : GenLoop.Homotopic γ' δ' :=
      Quotient.exact ((h.1 n hn).1 (Quotient.sound h1))
    have h4 := ContinuousMap.HomotopicRel.comp_continuousMap h3
      (ContinuousMap.mk _ (continuous_const_mul s))
    have e1 : (ContinuousMap.mk _ (continuous_const_mul s)).comp γ'.1 = γ.1 :=
      ContinuousMap.ext fun t => mul_inv_cancel_left s (γ t)
    have e2 : (ContinuousMap.mk _ (continuous_const_mul s)).comp δ'.1 = δ.1 :=
      ContinuousMap.ext fun t => mul_inv_cancel_left s (δ t)
    rw [e1, e2] at h4
    exact Quotient.sound h4
  · intro b
    obtain ⟨δ, rfl⟩ := Quotient.exists_rep b
    let δ' : Ω^ (Fin n) (spin V) ((p : C(S, spin V)) 1) :=
      ⟨(ContinuousMap.mk _ (continuous_const_mul (p s)⁻¹)).comp δ.1, fun y hy => by
        change (p s)⁻¹ * δ y = p 1
        rw [GenLoop.boundary δ y hy, map_one]
        exact inv_mul_cancel (p s)⟩
    obtain ⟨a, ha⟩ := (h.1 n hn).2 (Quotient.mk _ δ')
    obtain ⟨ε, rfl⟩ := Quotient.exists_rep a
    have h1 : ((p : C(S, spin V)).comp ε.1).HomotopicRel δ'.1 (Cube.boundary (Fin n)) :=
      Quotient.exact ha
    refine ⟨Quotient.mk _ ⟨(ContinuousMap.mk _ (continuous_const_mul s)).comp ε.1, fun y hy => ?_⟩,
      Quotient.sound ?_⟩
    · change s * ε y = s
      rw [GenLoop.boundary ε y hy, mul_one]
    · have h2 := h1.comp_continuousMap (ContinuousMap.mk _ (continuous_const_mul (p s)))
      rw [← hp] at h2
      have e1 : (ContinuousMap.mk _ (continuous_const_mul (p s))).comp δ'.1 = δ.1 :=
        ContinuousMap.ext fun t => mul_inv_cancel_left (p s) (δ t)
      rw [e1] at h2
      exact h2

/-- The base point is harmless, second condition: the third homotopy group of a string group is
trivial at every base point. -/
theorem IsStringGroup.subsingleton_homotopyGroup_three (h : IsStringGroup V p) (s : S) :
    Subsingleton (π_ 3 S s) := by
  have h1 := HomotopyGroup.subsingleton_of_homeomorph (Homeomorph.mulLeft s) h.2
  rwa [show Homeomorph.mulLeft s 1 = s from mul_one s] at h1

end BasePoint

section Invariance

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {S : Type*} [Group S] [TopologicalSpace S] [IsTopologicalGroup S] {p : S →ₜ* spin V}

/-- A topological group isomorphic to a string group of `V` is a string group of `V`, through the
composite homomorphism. -/
theorem IsStringGroup.comp_continuousMulEquiv (h : IsStringGroup V p) {S' : Type*} [Group S']
    [TopologicalSpace S'] [IsTopologicalGroup S'] (e : S' ≃ₜ* S) :
    IsStringGroup V (p.comp (e : S' →ₜ* S)) := by
  refine ⟨fun n hn => ?_, ?_⟩
  · have h1 := h.bijective_inducedMap hn (e 1)
    have h2 := bijective_inducedMap_of_inverse n
      ((e : S' →ₜ* S) : C(S', S)) ((e.symm : S →ₜ* S') : C(S, S')) e.symm_apply_apply
      e.apply_symm_apply 1
    have h3 : IsStringGroup.inducedMap n ((p.comp (e : S' →ₜ* S)) : C(S', spin V)) 1 =
        IsStringGroup.inducedMap n (p : C(S, spin V)) (e 1) ∘
          IsStringGroup.inducedMap n ((e : S' →ₜ* S) : C(S', S)) 1 :=
      funext fun c => Quotient.inductionOn c fun _ => rfl
    rw [h3]
    exact h1.comp h2
  · have h1 := HomotopyGroup.subsingleton_of_homeomorph e.symm.toHomeomorph
      (h.subsingleton_homotopyGroup_three (e 1))
    rwa [show e.symm.toHomeomorph (e 1) = 1 from e.symm_apply_apply 1] at h1

/-- Invariance under weak equivalences over `Spin(V)`: when a continuous homomorphism `q` from a
topological group `S'` to `S` induces bijections on all homotopy groups, the composite `p ∘ q`
makes `S'` a string group of `V` exactly when `p` makes `S` one. -/
theorem isStringGroup_comp_iff {S' : Type*} [Group S'] [TopologicalSpace S']
    [IsTopologicalGroup S'] (q : S' →ₜ* S)
    (hq : ∀ n : ℕ, Function.Bijective (IsStringGroup.inducedMap n (q : C(S', S)) 1)) :
    IsStringGroup V (p.comp q) ↔ IsStringGroup V p := by
  have hcomp : ∀ n : ℕ,
      IsStringGroup.inducedMap n ((p.comp q : S' →ₜ* spin V) : C(S', spin V)) 1 =
        IsStringGroup.inducedMap n (p : C(S, spin V)) ((q : C(S', S)) 1) ∘
          IsStringGroup.inducedMap n (q : C(S', S)) 1 :=
    fun n => funext fun c => Quotient.inductionOn c fun _ => rfl
  have hq1 : (q : C(S', S)) 1 = 1 := map_one q
  constructor
  · intro h
    refine ⟨fun n hn => ?_, ?_⟩
    · have h1 := h.1 n hn
      rw [hcomp n] at h1
      have h2 : Function.Bijective
          (IsStringGroup.inducedMap n (p : C(S, spin V)) ((q : C(S', S)) 1)) :=
        (Function.Bijective.of_comp_iff _ (hq n)).1 h1
      rw [hq1] at h2
      exact h2
    · have := h.2
      have h3 : Subsingleton (π_ 3 S ((q : C(S', S)) 1)) := (hq 3).2.subsingleton
      rw [hq1] at h3
      exact h3
  · intro h
    refine ⟨fun n hn => ?_, ?_⟩
    · rw [hcomp n]
      exact (h.bijective_inducedMap hn _).comp (hq n)
    · have := h.subsingleton_homotopyGroup_three ((q : C(S', S)) 1)
      exact (hq 3).1.subsingleton

end Invariance

end InnerProductSpace
