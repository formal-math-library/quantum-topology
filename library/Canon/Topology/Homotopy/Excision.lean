import Canon.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup

universe u

open Set unitInterval

namespace Topology

/-- A triad `(X; A, B)`: a space `X` together with two subspaces `A` (`left`) and `B` (`right`),
with no containment assumed between them (unlike a triple `(X, A, B)`, which needs
`B ⊆ A ⊆ X`).

See more: May, A Concise Course in Algebraic Topology, §7, unnumbered, prose (p. 79).
Catalogue: ht-def-triad. -/
structure Triad (X : Type u) [TopologicalSpace X] where
  /-- The first subspace `A`. -/
  left : Set X
  /-- The second subspace `B`. -/
  right : Set X

/-- A CW triad `(X; A, B)`: a CW complex `X` together with subcomplexes `A` (`left`) and `B`
(`right`) such that `X = A ∪ B`.

See more: May, A Concise Course in Algebraic Topology, §7, unnumbered, prose (p. 79).
Catalogue: ht-def-cw-triad. -/
structure CWTriad (X : Type u) [TopologicalSpace X] [CWSpace X] where
  /-- The subcomplex `A`. -/
  left : RelCWComplex.Subcomplex (univ : Set X)
  /-- The subcomplex `B`. -/
  right : RelCWComplex.Subcomplex (univ : Set X)
  /-- The two subcomplexes cover `X`. -/
  union_eq : (left : Set X) ∪ right = univ

namespace Triad

variable {X : Type u} [TopologicalSpace X]

/-- A map of tetrads `f : (I^q; I^{q-2} × {1} × I, I^{q-1} × {1}, J^{q-2} × I ∪ I^{q-1} × {0}) →
(X; A, B, x)` for `q = n + 2`, where `J^{q-2} = ∂I^{q-2} × I ∪ I^{q-2} × {0} ⊂ I^{q-1}`. The
face where coordinate `(Fin.last n).castSucc` is `1` goes to `A`. The face where the last
coordinate is `1` goes to `B`. The faces where the last coordinate or coordinate
`(Fin.last n).castSucc` is `0`, or one of the first `n` coordinates is `0` or `1`, go to `x`.

See more: May, A Concise Course in Algebraic Topology, §11.3, unnumbered Definition (p. 86).
Catalogue: ht-def-triad-homotopy-groups. -/
def IsTetradMap (T : Triad X) (x : X) (n : ℕ) (f : C(I^(Fin (n + 2)), X)) : Prop :=
  (∀ y : I^(Fin (n + 2)), y (Fin.last n).castSucc = 1 → f y ∈ T.left) ∧
  (∀ y : I^(Fin (n + 2)), y (Fin.last (n + 1)) = 1 → f y ∈ T.right) ∧
  ∀ y : I^(Fin (n + 2)), (y (Fin.last (n + 1)) = 0 ∨ y (Fin.last n).castSucc = 0 ∨
    ∃ i : Fin n, y i.castSucc.castSucc = 0 ∨ y i.castSucc.castSucc = 1) → f y = x

/-- Homotopy of maps of tetrads: `f ≃ g` when there is a homotopy from `f` to `g` every stage of
which is a map of tetrads `(I^{n+2}; …) → (X; A, B, x)`.

See more: May, A Concise Course in Algebraic Topology, §11.3, unnumbered Definition (p. 86).
Catalogue: ht-def-triad-homotopy-groups. -/
def homotopySetoid (T : Triad X) (n : ℕ) (x : X) :
    Setoid {f : C(I^(Fin (n + 2)), X) // T.IsTetradMap x n f} where
  r f g := ContinuousMap.HomotopicWith f.1 g.1 (T.IsTetradMap x n)
  iseqv := ⟨fun f ↦ ContinuousMap.HomotopicWith.refl _ f.2, fun h ↦ h.symm, fun h k ↦ h.trans k⟩

/-- The triad homotopy set `π_{n+2}(X; A, B)` of a triad with basepoint `x ∈ C = A ∩ B`: the
homotopy classes of maps of tetrads `(I^{n+2}; I^n × {1} × I, I^{n+1} × {1},
J^n × I ∪ I^{n+1} × {0}) → (X; A, B, x)`. Equivalently it is
`π_{n+1}(P(X; x, B), P(A; x, C))`, relative homotopy classes of paths from `x` to `B`.

See more: May, A Concise Course in Algebraic Topology, §11.3, unnumbered Definition (p. 86).
Catalogue: ht-def-triad-homotopy-groups. -/
def HomotopyGroup (T : Triad X) (n : ℕ) (x : ↥(T.left ∩ T.right)) : Type u :=
  Quotient (T.homotopySetoid n x)

/-- The basepoint of `π_{n+2}(X; A, B)`: the class of the constant map at `x`. It is a map of
tetrads because `x ∈ A ∩ B`.

See more: May, A Concise Course in Algebraic Topology, §11.3, unnumbered Definition (p. 86).
Catalogue: ht-def-triad-homotopy-groups. -/
instance (T : Triad X) (n : ℕ) (x : ↥(T.left ∩ T.right)) : Inhabited (T.HomotopyGroup n x) :=
  ⟨Quotient.mk (T.homotopySetoid n x)
    ⟨ContinuousMap.const _ x, fun _ _ ↦ x.2.1, fun _ _ ↦ x.2.2, fun _ _ ↦ rfl⟩⟩

/-- The class `[f] ∈ π_{n+2}(X; A, B)` of a map of tetrads `f`.

See more: May, A Concise Course in Algebraic Topology, §11.3, unnumbered Definition (p. 86).
Catalogue: ht-def-triad-homotopy-groups. -/
def HomotopyGroup.mk {T : Triad X} {n : ℕ} {x : ↥(T.left ∩ T.right)}
    (f : {f : C(I^(Fin (n + 2)), X) // T.IsTetradMap x n f}) : T.HomotopyGroup n x :=
  Quotient.mk (T.homotopySetoid n x) f

/-- The space `Y` of maps of tetrads `(I^2; {1} × I, I × {1}, {0} × I ∪ I × {0}) → (X; A, B, x)`
(the case `q = 2`, with first coordinate the `A`-face coordinate and second the path coordinate),
with the compact-open topology. Currying identifies `π_{n+2}(X; A, B)` with `π_n(Y)`.

See more: May, A Concise Course in Algebraic Topology, §11.3, unnumbered Definition (p. 86).
Catalogue: ht-def-triad-homotopy-groups. -/
abbrev SquareSpace (T : Triad X) (x : X) : Type u :=
  {f : C(I^(Fin 2), X) // T.IsTetradMap x 0 f}

/-- The basepoint of `Triad.SquareSpace`: the constant map at `x ∈ A ∩ B`.

See more: May, A Concise Course in Algebraic Topology, §11.3, unnumbered Definition (p. 86).
Catalogue: ht-def-triad-homotopy-groups. -/
def squareBase (T : Triad X) (x : ↥(T.left ∩ T.right)) : T.SquareSpace x :=
  ⟨ContinuousMap.const _ x, fun _ _ ↦ x.2.1, fun _ _ ↦ x.2.2, fun _ _ ↦ rfl⟩

/-- Currying `I^{n+2} = I^n × I^2`: the maps of tetrads `f : I^{n+2} → X` are the based `n`-cubes
`u ↦ (v ↦ f (u, v))` in the space `Triad.SquareSpace` of maps of tetrads `I^2 → X`.

See more: May, A Concise Course in Algebraic Topology, §11.3, unnumbered Definition (p. 86).
Catalogue: ht-def-triad-homotopy-groups. -/
def curryEquiv (T : Triad X) (n : ℕ) (x : ↥(T.left ∩ T.right)) :
    {f : C(I^(Fin (n + 2)), X) // T.IsTetradMap x n f} ≃
      GenLoop (Fin n) (T.SquareSpace x) (T.squareBase x) :=
  have comp_append : ∀ {f : C(I^(Fin (n + 2)), X)}, T.IsTetradMap x n f → ∀ u : I^(Fin n),
      T.IsTetradMap x 0 (f.comp ⟨fun v : I^(Fin 2) ↦ Fin.append u v, by fun_prop⟩) := by
    intro f hf u
    refine ⟨fun v hv ↦ hf.1 _ ((Fin.append_right u v 0).trans hv),
      fun v hv ↦ hf.2.1 _ ((Fin.append_right u v 1).trans hv), fun v hv ↦ hf.2.2 _ ?_⟩
    rcases hv with hv | hv | ⟨i, _⟩
    · exact Or.inl ((Fin.append_right u v 1).trans hv)
    · exact Or.inr (Or.inl ((Fin.append_right u v 0).trans hv))
    · exact i.elim0
  have on_boundary : ∀ {f : C(I^(Fin (n + 2)), X)}, T.IsTetradMap x n f →
      ∀ u ∈ Cube.boundary (Fin n), ∀ v : I^(Fin 2), f (Fin.append u v) = x := by
    rintro f hf u ⟨i, hi⟩ v
    refine hf.2.2 _ (Or.inr (Or.inr ⟨i, ?_⟩))
    rwa [show i.castSucc.castSucc = Fin.castAdd 2 i from rfl, Fin.append_left]
  have uncurry : ∀ g : C(I^(Fin n), T.SquareSpace x),
      (∀ u ∈ Cube.boundary (Fin n), g u = T.squareBase x) →
      T.IsTetradMap x n ⟨fun y ↦ (g fun i ↦ y (Fin.castAdd 2 i)).1 fun j ↦ y (Fin.natAdd n j),
        by fun_prop⟩ := by
    intro g hg
    refine ⟨fun y hy ↦ (g _).2.1 _ hy, fun y hy ↦ (g _).2.2.1 _ hy, fun y hy ↦ ?_⟩
    rcases hy with hy | hy | ⟨i, hi⟩
    · exact (g _).2.2.2 _ (Or.inl hy)
    · exact (g _).2.2.2 _ (Or.inr (Or.inl hy))
    · change (g _).1 _ = _
      rw [hg _ ⟨i, hi⟩]
      rfl
  { toFun f := ⟨⟨fun u ↦ ⟨_, comp_append f.2 u⟩,
        (ContinuousMap.continuous_of_continuous_uncurry _ (by
          exact f.1.continuous.comp (Fin.continuous_append n 2))).subtype_mk _⟩,
      fun _ hu ↦ Subtype.ext (ContinuousMap.ext fun v ↦ on_boundary f.2 _ hu v)⟩
    invFun g := ⟨_, uncurry g.1 g.2⟩
    left_inv f := Subtype.ext (ContinuousMap.ext fun _ ↦ congrArg f.1 Fin.append_castAdd_natAdd)
    right_inv g := GenLoop.ext _ _ fun u ↦ Subtype.ext (ContinuousMap.ext fun v ↦ by
      change (g fun i ↦ Fin.append u v (Fin.castAdd 2 i)).1
        (fun j ↦ Fin.append u v (Fin.natAdd n j)) = (g u).1 v
      simp only [Fin.append_left, Fin.append_right]) }

/-- `π_{n+2}(X; A, B) ≃ π_n(Y)` for `Y` the space `Triad.SquareSpace` of maps of tetrads
`I^2 → X`, based at the constant map: the class of `f` goes to the class of its curried cube.
Homotopies through maps of tetrads `I^{n+2} → X` are, after currying, the homotopies rel `∂I^n`
of based `n`-cubes in `Triad.SquareSpace`.

See more: May, A Concise Course in Algebraic Topology, §11.3, unnumbered Definition (p. 86).
Catalogue: ht-def-triad-homotopy-groups. -/
def homotopyGroupEquiv (T : Triad X) (n : ℕ) (x : ↥(T.left ∩ T.right)) :
    T.HomotopyGroup n x ≃ HomotopyGroup.Pi n (T.SquareSpace x) (T.squareBase x) :=
  Quotient.congr (T.curryEquiv n x) fun f g ↦ by
    constructor
    · rintro ⟨H⟩
      exact ⟨{
        toFun := fun p ↦ T.curryEquiv n x ⟨_, H.prop p.1⟩ p.2
        continuous_toFun := (ContinuousMap.continuous_of_continuous_uncurry _ (by
          exact H.continuous.comp (continuous_fst.fst.prodMk
            ((Fin.continuous_append n 2).comp
              (continuous_fst.snd.prodMk continuous_snd))))).subtype_mk _
        map_zero_left := fun u ↦ Subtype.ext (ContinuousMap.ext fun v ↦ H.apply_zero _)
        map_one_left := fun u ↦ Subtype.ext (ContinuousMap.ext fun v ↦ H.apply_one _)
        prop' := fun t u hu ↦ ((T.curryEquiv n x ⟨_, H.prop t⟩).2 u hu).trans
          ((T.curryEquiv n x f).2 u hu).symm }⟩
    · rintro ⟨K⟩
      have hK : ∀ t, ∀ u ∈ Cube.boundary (Fin n), K.curry t u = T.squareBase x := fun t u hu ↦
        (K.eq_fst t hu).trans ((T.curryEquiv n x f).2 u hu)
      exact ⟨{
        toFun := fun p ↦ (K (p.1, fun i ↦ p.2 (Fin.castAdd 2 i))).1 fun j ↦ p.2 (Fin.natAdd n j)
        continuous_toFun := by fun_prop
        map_zero_left := fun y ↦ by
          rw [K.apply_zero]
          exact congrArg f.1 Fin.append_castAdd_natAdd
        map_one_left := fun y ↦ by
          rw [K.apply_one]
          exact congrArg g.1 Fin.append_castAdd_natAdd
        prop' := fun t ↦ ((T.curryEquiv n x).symm ⟨K.curry t, hK t⟩).2 }⟩

/-- The group `π_q(X; A, B)` for `q = n + 3 ≥ 3`, transported from `π_{n+1}(Y)` along
`Triad.homotopyGroupEquiv`: the product is concatenation in a coordinate of `I^{q-2}`, in the
field's order (`[f] * [g]` is `f` followed by `g`, the opposite of Mathlib's `π_{n+1}(Y)`), and
the identity is the class of the constant map.

See more: May, A Concise Course in Algebraic Topology, §11.3, unnumbered Definition (p. 86).
Catalogue: ht-def-triad-homotopy-groups. -/
noncomputable instance instGroup (T : Triad X) (n : ℕ) (x : ↥(T.left ∩ T.right)) :
    Group (T.HomotopyGroup (n + 1) x) :=
  ((T.homotopyGroupEquiv (n + 1) x).trans MulOpposite.opEquiv).group

/-- The group `π_q(X; A, B)` is abelian for `q = n + 4 ≥ 4`.

See more: May, A Concise Course in Algebraic Topology, §11.3, unnumbered Definition (p. 86).
Catalogue: ht-def-triad-homotopy-groups. -/
noncomputable instance instCommGroup (T : Triad X) (n : ℕ) (x : ↥(T.left ∩ T.right)) :
    CommGroup (T.HomotopyGroup (n + 2) x) where
  mul_comm a b := by
    change (T.homotopyGroupEquiv (n + 2) x).symm (_ * _) =
      (T.homotopyGroupEquiv (n + 2) x).symm (_ * _)
    rw [mul_comm]

end Triad

end Topology
