import Mathlib.Topology.Homotopy.HomotopyGroup
import Canon.Topology.Homotopy.HSpaces.Samelson
import Canon.AlgebraicTopology.LoopSpace.Basic
import Mathlib.Topology.CompactOpen

universe u

open CategoryTheory unitInterval Topology Topology.Homotopy

namespace Cube

variable (M N : Type*)

/-- The quotient `Iᴺ/∂Iᴺ`: the `n`-sphere `e⁰ ∪ eⁿ` for `N = Fin n`, `n ≥ 1` (characteristic map
the quotient map); for `N` empty the boundary is empty and the quotient is a point.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.11.1.
See more: Miller, Lectures on Algebraic Topology (18.905/906), Lecture 46 (Sⁿ = Iⁿ/∂Iⁿ); Lecture 69,
after Proposition 69.6.
Catalogue: ht-con-whitehead-product-attaching-map. -/
def BoundaryQuot : Type _ :=
  Quot fun u v : I^N => u ∈ boundary N ∧ v ∈ boundary N

/-- The quotient topology on `Iᴺ/∂Iᴺ`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.11.1.
See more: Miller, Lectures on Algebraic Topology (18.905/906), Lecture 46 (Sⁿ = Iⁿ/∂Iⁿ); Lecture 69,
after Proposition 69.6.
Catalogue: ht-con-whitehead-product-attaching-map. -/
instance : TopologicalSpace (BoundaryQuot N) :=
  inferInstanceAs (TopologicalSpace (Quot _))

variable {N} in
/-- The class `[u] ∈ Iᴺ/∂Iᴺ` of a point of the cube.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.11.1.
See more: Miller, Lectures on Algebraic Topology (18.905/906), Lecture 46 (Sⁿ = Iⁿ/∂Iⁿ); Lecture 69,
after Proposition 69.6.
Catalogue: ht-con-whitehead-product-attaching-map. -/
def BoundaryQuot.mk (u : I^N) : BoundaryQuot N := Quot.mk _ u

/-- The basepoint of `Iᴺ/∂Iᴺ`: the class of the corner `0` (the boundary, for `N` nonempty).
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.11.1.
See more: Miller, Lectures on Algebraic Topology (18.905/906), Lecture 46 (Sⁿ = Iⁿ/∂Iⁿ); Lecture 69,
after Proposition 69.6.
Catalogue: ht-con-whitehead-product-attaching-map. -/
def BoundaryQuot.base : BoundaryQuot N := BoundaryQuot.mk fun _ => 0

/-- The boundary `∂(Iᴹ × Iᴺ) = ∂Iᴹ × Iᴺ ∪ Iᴹ × ∂Iᴺ` of the top cell of `Sᴹ × Sᴺ`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.11.1.
See more: Miller, Lectures on Algebraic Topology, Lecture 69, after Proposition 69.6; Lawson, An
introduction to Bousfield localization, arXiv:2002.03888, Example 7.4.
Catalogue: ht-con-whitehead-product-attaching-map. -/
def prodBoundary : Set ((I^M) × (I^N)) := {p | p.1 ∈ boundary M ∨ p.2 ∈ boundary N}

/-- The wedge `Sᴹ ∨ Sᴺ ⊆ Sᴹ × Sᴺ`: pairs with a coordinate at the basepoint.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.11.1.
See more: Miller, Lectures on Algebraic Topology (18.905/906), Lecture 46 (Sⁿ = Iⁿ/∂Iⁿ); Lecture 69,
after Proposition 69.6.
Catalogue: ht-con-whitehead-product-attaching-map. -/
def boundaryQuotWedge : Set (BoundaryQuot M × BoundaryQuot N) :=
  {p | p.1 = BoundaryQuot.base M ∨ p.2 = BoundaryQuot.base N}

/-- The attaching map `∂(Iᴹ × Iᴺ) → Sᴹ ∨ Sᴺ`, `(u, v) ↦ ([u], [v])`, of the top cell
`eᵏ × eˡ` of `Sᵏ × Sˡ`: the characteristic map `Iᴹ × Iᴺ → Sᴹ × Sᴺ` restricted to the boundary.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §10.11.1.
See more: Miller, Lectures on Algebraic Topology (18.905/906), Lecture 46 (Sⁿ = Iⁿ/∂Iⁿ); Lecture 69,
after Proposition 69.6.
Catalogue: ht-con-whitehead-product-attaching-map. -/
def whiteheadAttachingMap : C(prodBoundary M N, boundaryQuotWedge M N) where
  toFun y := ⟨(BoundaryQuot.mk y.1.1, BoundaryQuot.mk y.1.2), Or.imp
    (fun h => Quot.sound ⟨h, let ⟨i, _⟩ := h; ⟨i, Or.inl rfl⟩⟩)
    (fun h => Quot.sound ⟨h, let ⟨i, _⟩ := h; ⟨i, Or.inl rfl⟩⟩) y.2⟩
  continuous_toFun :=
    ((continuous_quot_mk.prodMap continuous_quot_mk).comp continuous_subtype_val).subtype_mk _

end Cube

namespace GenLoop

variable {M N X : Type*} [TopologicalSpace X] {x : X}

open scoped Classical in
/-- The map `f ∨ g : Sᴹ ∨ Sᴺ → X` induced by `f : (Iᴹ, ∂) → (X, x)` and `g : (Iᴺ, ∂) → (X, x)`.
See more: Miller, Lectures on Algebraic Topology, Lecture 69, after Prop 69.6.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 10.47.
See more: Miller, Lectures on Algebraic Topology (18.905/906), Lecture 69, after Proposition 69.6;
Schwede, Global homotopy theory, arXiv:1802.09382.
Original citation: May, Ponto, More Concise Algebraic Topology, §9.3.
See more: Miller, Lectures on Algebraic Topology, Lecture 69, after Proposition 69.6.
See more: Teleman, Five Lectures on Topological Field Theory, §3.13, unnumbered.
Catalogue: ht-def-whitehead-product. -/
noncomputable def wedgeLift (f : Ω^ M X x) (g : Ω^ N X x) : Cube.boundaryQuotWedge M N → X :=
  fun p => if p.1.1 = Cube.BoundaryQuot.base M then
    Quot.lift g (fun a b h => (boundary g a h.1).trans (boundary g b h.2).symm) p.1.2
  else Quot.lift f (fun a b h => (boundary f a h.1).trans (boundary f b h.2).symm) p.1.1

end GenLoop

namespace HomotopyGroup

variable {X : Type*} [TopologicalSpace X] {x : X} {p q : ℕ}

open scoped Classical in
/-- The *Whitehead product* `c = [a, b] ∈ π_{k+l-1}(X)`, `a ∈ πₖ(X)`, `b ∈ πₗ(X)`, `k = p + 1`,
`l = q + 1`: for representatives `f, g, γ`, `(f ∨ g) ∘ a : ∂(Iᵏ × Iˡ) → Sᵏ ∨ Sˡ → X` is homotopic
rel the corner to `γ(u, v₁, …, v_{l-1})` on the face `v_l = 0` and `x` elsewhere.
See more: Miller, Lectures on Algebraic Topology, Lecture 69, after Prop 69.6.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 10.47.
See more: Miller, Lectures on Algebraic Topology (18.905/906), Lecture 69, after Proposition 69.6;
Schwede, Global homotopy theory, arXiv:1802.09382.
Original citation: May, Ponto, More Concise Algebraic Topology, §9.3.
See more: Miller, Lectures on Algebraic Topology, Lecture 69, after Proposition 69.6.
See more: Teleman, Five Lectures on Topological Field Theory, §3.13, unnumbered.
Catalogue: ht-def-whitehead-product. -/
def IsWhiteheadProduct (a : HomotopyGroup (Fin (p + 1)) X x)
    (b : HomotopyGroup (Fin (q + 1)) X x) (c : HomotopyGroup (Fin (p + 1 + q)) X x) : Prop :=
  ∃ (f : Ω^ (Fin (p + 1)) X x) (g : Ω^ (Fin (q + 1)) X x) (γ : Ω^ (Fin (p + 1 + q)) X x),
    (⟦f⟧ : HomotopyGroup _ X x) = a ∧ (⟦g⟧ : HomotopyGroup _ X x) = b ∧
    (⟦γ⟧ : HomotopyGroup _ X x) = c ∧
    ∃ H : C(I × Cube.prodBoundary (Fin (p + 1)) (Fin (q + 1)), X),
      (∀ y, H (0, y) = GenLoop.wedgeLift f g (Cube.whiteheadAttachingMap _ _ y)) ∧
      (∀ y, H (1, y) =
        if y.1.2 (Fin.last q) = 0 then γ (Fin.append y.1.1 (Fin.init y.1.2)) else x) ∧
      ∀ t y, y.1 = (fun _ => 0, fun _ => 0) → H (t, y) = x

end HomotopyGroup

namespace PointedTopCat

/-- The smash product `J ∧ K` of based spaces, based at `j₀ ∧ k₀`.
Original citation: May, Ponto, More Concise Algebraic Topology, §9.3.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §3, Example (Whitehead
Products), after Proposition 23.
Catalogue: ht-def-whitehead-product-2. -/
def smashProduct (J K : PointedTopCat.{u}) : PointedTopCat.{u} :=
  of (SmashProduct J.pt K.pt) (SmashProduct.base J.pt K.pt)

/-- The *generalized Whitehead product* of `f : ΣJ → X` and `g : ΣK → X`, as a graph: a map
`h : Σ(J ∧ K) → X` represents it when the adjoint `J ∧ K → ΩX` of `h` is a generalized Samelson
product of the adjoints of `f` and `g`.
Original citation: May, Ponto, More Concise Algebraic Topology, §9.3.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §3, Example (Whitehead
Products), after Proposition 23.
Catalogue: ht-def-whitehead-product-2. -/
def IsWhiteheadProduct {J K X : PointedTopCat.{u}} (f : suspension.obj J ⟶ X)
    (g : suspension.obj K ⟶ X) (h : suspension.obj (smashProduct J K) ⟶ X) : Prop :=
  Path.IsSamelsonProduct X.pt J.pt K.pt (suspensionLoopAdjunction.homEquiv _ _ f).right.hom
    (suspensionLoopAdjunction.homEquiv _ _ g).right.hom
    (suspensionLoopAdjunction.homEquiv _ _ h).right.hom

namespace EHPSequence

variable {X : PointedTopCat.{u}} {m : ℕ}

variable (X) in
/-- The contraction `(s, [x, t]) ↦ [x, (1 - s)t] ∧ [x, (1 - s)t + s]` of the diagonal map
`ΣX → ΣX ∧ ΣX` to the base point. -/
def diagonalContraction : C(I × (suspension.obj X).right,
    (smashProduct (suspension.obj X) (suspension.obj X)).right) where
  toFun p := Quot.lift (fun q : X.right × I => SmashProduct.mk _ _
      (Quot.mk _ (q.1, σ p.1 * q.2)) (Quot.mk _ (q.1, σ (σ p.1 * σ q.2))))
    (fun q q' h => by
      have key : ∀ r : X.right × I, SuspensionCollapsed X.pt r →
          SmashProduct.mk (suspension.obj X).pt (suspension.obj X).pt
            (Quot.mk _ (r.1, σ p.1 * r.2)) (Quot.mk _ (r.1, σ (σ p.1 * σ r.2))) =
          SmashProduct.base _ _ := by
        rintro ⟨x, t⟩ (h | h | h)
        · exact Quot.sound ⟨.inl (Quot.sound ⟨.inl h, .inl rfl⟩), .inl rfl⟩
        · exact Quot.sound ⟨.inl (Quot.sound ⟨.inr (.inl (by simp_all)), .inl rfl⟩), .inl rfl⟩
        · exact Quot.sound ⟨.inr (Quot.sound ⟨.inr (.inr (by simp_all)), .inl rfl⟩), .inl rfl⟩
      exact (key q h.1).trans (key q' h.2).symm) p.2
  continuous_toFun := isQuotientMap_quot_mk.continuous_lift_prod_right <|
    continuous_quot_mk.comp <| (continuous_quot_mk.comp (by fun_prop)).prodMk
      (continuous_quot_mk.comp (by fun_prop))

/-- The map `(s, y ∧ x) ↦ y ∧ [x, s]`, which suspends the second factor. -/
def suspendRight (Y X : PointedTopCat.{u}) :
    C(I × (smashProduct Y X).right, (smashProduct Y (suspension.obj X)).right) where
  toFun p := Quot.lift (fun q : Y.right × X.right => SmashProduct.mk _ _ q.1 (Quot.mk _ (q.2, p.1)))
    (fun q q' h => by
      have key : ∀ r : Y.right × X.right, (r.1 = Y.pt ∨ r.2 = X.pt) →
          SmashProduct.mk Y.pt (suspension.obj X).pt r.1 (Quot.mk _ (r.2, p.1)) =
            SmashProduct.base _ _ := by
        rintro ⟨y, x⟩ (h | h)
        · exact Quot.sound ⟨.inl h, .inl rfl⟩
        · exact Quot.sound ⟨.inr (Quot.sound ⟨.inl h, .inl rfl⟩), .inl rfl⟩
      exact (key q h.1).trans (key q' h.2).symm) p.2
  continuous_toFun := isQuotientMap_quot_mk.continuous_lift_prod_right <|
    continuous_quot_mk.comp <| (by fun_prop : Continuous fun p : I × (Y.right × X.right) =>
      p.2.1).prodMk (continuous_quot_mk.comp (by fun_prop))

theorem diagonalContraction_zero (y : (suspension.obj X).right) :
    diagonalContraction X (0, y) = SmashProduct.mk _ _ y y := by
  induction y using Quot.ind with | mk q => ?_
  obtain ⟨x, t⟩ := q
  change SmashProduct.mk _ _ (Quot.mk _ (x, σ 0 * t)) (Quot.mk _ (x, σ (σ 0 * σ t))) = _
  rw [symm_zero, one_mul, one_mul, symm_symm]
  rfl

/-- The *Hopf map* of `f : I^{m+1} → ΣX`: the diagonal map of `ΣX` along `f` is contracted in two
ways, in `ΣX` (for `s ≤ 1/2`, backwards) and in the last coordinate of the cube (for `s ≥ 1/2`). -/
noncomputable def hopfMap (f : C(I^Fin (m + 1), (suspension.obj X).right)) :
    C(I × (I^Fin (m + 1)), (smashProduct (suspension.obj X) (suspension.obj X)).right) where
  toFun p :=
    if (p.1 : ℝ) ≤ 1 / 2 then
      diagonalContraction X (Set.projIcc 0 1 zero_le_one (1 - 2 * (p.1 : ℝ)), f p.2)
    else
      let r := Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (p.1 : ℝ) - 1)
      SmashProduct.mk _ _ (f (Function.update p.2 (Fin.last m) (σ r * p.2 (Fin.last m))))
        (f (Function.update p.2 (Fin.last m) (σ (σ r * σ (p.2 (Fin.last m))))))
  continuous_toFun := by
    refine Continuous.if_le ?_ ?_ (by fun_prop) continuous_const fun p hp => ?_
    · exact (diagonalContraction X).continuous.comp
        ((continuous_projIcc.comp (by fun_prop)).prodMk (by fun_prop))
    · have hr : Continuous fun p : I × (I^Fin (m + 1)) =>
          Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (p.1 : ℝ) - 1) :=
        continuous_projIcc.comp (by fun_prop)
      exact continuous_quot_mk.comp <|
        (f.continuous.comp (continuous_snd.update _ (by fun_prop))).prodMk
          (f.continuous.comp (continuous_snd.update _ (by fun_prop)))
    · have h₁ : Set.projIcc (0 : ℝ) 1 zero_le_one (1 - 2 * (p.1 : ℝ)) = 0 := by
        rw [hp]; norm_num
      have h₂ : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (p.1 : ℝ) - 1) = 0 := by
        rw [hp]; norm_num
      simp only [h₁, h₂, diagonalContraction_zero, symm_zero, one_mul, symm_symm,
        Function.update_eq_self]
      rfl

/-- `b ∈ π_{m+1}(ΣX ∧ X)` is the *Hopf invariant* of `a ∈ π_{m+1}(ΣX)`: the suspension of `b` is the
class of the Hopf map of `a`. -/
def IsHopfInvariant (a : HomotopyGroup (Fin (m + 1)) (suspension.obj X).right (suspension.obj X).pt)
    (b : HomotopyGroup (Fin (m + 1)) (smashProduct (suspension.obj X) X).right
      (smashProduct (suspension.obj X) X).pt) : Prop :=
  ∃ (f : Ω^ (Fin (m + 1)) (suspension.obj X).right (suspension.obj X).pt)
    (g : Ω^ (Fin (m + 1)) (smashProduct (suspension.obj X) X).right
      (smashProduct (suspension.obj X) X).pt),
    (⟦f⟧ : HomotopyGroup _ _ _) = a ∧ (⟦g⟧ : HomotopyGroup _ _ _) = b ∧
    (hopfMap f.1).HomotopicRel ((suspendRight (suspension.obj X) X).comp
      ((ContinuousMap.id I).prodMap g.1)) {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ Cube.boundary _}

open scoped Classical in
/-- `c ∈ π_{m+1}(X)` is the *boundary* of `b ∈ π_{m+3}(ΣX ∧ X)`: the suspension of `c` has a
null-homotopy `f`, the cube's coordinate `m + 1` being time, whose Hopf invariant is `b`.  At time
`0`, where `f` is a suspension, the two contractions in its Hopf map agree and cancel. -/
def IsHopfBoundary (b : HomotopyGroup (Fin (m + 3)) (smashProduct (suspension.obj X) X).right
      (smashProduct (suspension.obj X) X).pt) (c : HomotopyGroup (Fin (m + 1)) X.right X.pt) :
    Prop :=
  ∃ (g : Ω^ (Fin (m + 3)) (smashProduct (suspension.obj X) X).right
      (smashProduct (suspension.obj X) X).pt) (γ : Ω^ (Fin (m + 1)) X.right X.pt)
    (f : C(I^Fin (m + 3), (suspension.obj X).right))
    (G : C(I × I × (I^Fin (m + 3)), (smashProduct (suspension.obj X) (suspension.obj X)).right)),
    (⟦g⟧ : HomotopyGroup _ _ _) = b ∧ (⟦γ⟧ : HomotopyGroup _ _ _) = c ∧
    (∀ t ∈ Cube.boundary _, f t = if Fin.init t (Fin.last _) = 0 then
      Quot.mk _ (γ (Fin.init (Fin.init t)), t (Fin.last _)) else (suspension.obj X).pt) ∧
    (∀ p, G (0, p) = hopfMap f p) ∧
    (∀ p, G (1, p) = suspendRight (suspension.obj X) X (p.1, g p.2)) ∧
    ∀ r s t, (s = 0 ∨ s = 1 ∨ t ∈ Cube.boundary _) → G (r, s, t) =
      if Fin.init t (Fin.last _) = 0 then
        diagonalContraction X (r ⊔ Set.projIcc 0 1 zero_le_one |1 - 2 * (s : ℝ)|, f t)
      else (smashProduct (suspension.obj X) (suspension.obj X)).pt

end EHPSequence

/-- The EHP maps of `X` (`(n-1)`-connected in the theorem): `E : πₖ(X) → π_{k+1}(ΣX)` the
suspension (*Einhängung*), `H : π_{k+1}(ΣX) → π_{k+1}(ΣX ∧ X)` the Hopf invariant and
`P : π_{k+1}(ΣX ∧ X) → π_{k-1}(X)` the boundary map (its image is generated by Whitehead products),
exact for `k ≤ 3n - 2`; `m = k - 1` (`E`, `H`), `k - 2` (`P`).

A standard treatment has `H` and `P` in the range `k ≤ 3n - 2` alone; their values outside it mean nothing.
The law for `H` starts at `k = 2`: for `k = 1` the target is trivial when `X` is `(n-1)`-connected.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 324.
See more: Ranicki, Algebraic and Geometric Surgery, Proposition 5.78, proof of (iv).
Catalogue: ht-not-names-e-h-p-for-the-maps-in-the-ehp-sequence. -/
structure EHPSequence (X : PointedTopCat.{u}) (n : ℕ) where
  /-- The suspension homomorphism `E : π_{m+1}(X) → π_{m+2}(ΣX)`. -/
  E (m : ℕ) : HomotopyGroup (Fin (m + 1)) X.right X.pt →*
    HomotopyGroup (Fin (m + 2)) (suspension.obj X).right (suspension.obj X).pt
  /-- `H : π_{m+2}(ΣX) → π_{m+2}(ΣX ∧ X)`. -/
  H (m : ℕ) : HomotopyGroup (Fin (m + 2)) (suspension.obj X).right (suspension.obj X).pt →*
    HomotopyGroup (Fin (m + 2)) (smashProduct (suspension.obj X) X).right
      (smashProduct (suspension.obj X) X).pt
  /-- `P : π_{m+3}(ΣX ∧ X) → π_{m+1}(X)`. -/
  P (m : ℕ) : HomotopyGroup (Fin (m + 3)) (smashProduct (suspension.obj X) X).right
    (smashProduct (suspension.obj X) X).pt →* HomotopyGroup (Fin (m + 1)) X.right X.pt
  /-- `E[f] = [Σf]`, `Σf(t) = [f(t₀, …, t_m), t_{m+1}]`. -/
  E_mk (m : ℕ) (f : Ω^ (Fin (m + 1)) X.right X.pt) (g : Ω^ (Fin (m + 2))
    (suspension.obj X).right (suspension.obj X).pt)
    (hg : ∀ t, g t = Quot.mk _ (f (Fin.init t), t (Fin.last _))) : E m ⟦f⟧ = ⟦g⟧
  /-- Exactness at `π_{k+1}(ΣX)`, `k = m + 1 ≤ 3n - 2`. -/
  range_E (m : ℕ) (hm : m + 1 ≤ 3 * n - 2) : (E m).range = (H m).ker
  /-- Exactness at `π_{k+1}(ΣX ∧ X)`, `k = m + 2 ≤ 3n - 2`. -/
  range_H (m : ℕ) (hm : m + 2 ≤ 3 * n - 2) : (H (m + 1)).range = (P m).ker
  /-- Exactness at `π_{k-1}(X)`, `k = m + 2 ≤ 3n - 2`. -/
  range_P (m : ℕ) (hm : m + 2 ≤ 3 * n - 2) : (P m).range = (E m).ker
  /-- `H` is the Hopf invariant, `k = m + 2 ≤ 3n - 2`. -/
  H_eq_iff (m : ℕ) (hm : m + 2 ≤ 3 * n - 2) a b :
    H (m + 1) a = b ↔ EHPSequence.IsHopfInvariant a b := by intros; omega
  /-- `P` is the boundary map, `k = m + 2 ≤ 3n - 2`. -/
  P_eq_iff (m : ℕ) (hm : m + 2 ≤ 3 * n - 2) b c :
    P m b = c ↔ EHPSequence.IsHopfBoundary b c := by intros; omega

/-- The sphere `Sⁿ = Iⁿ/∂Iⁿ` as a based space.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 324.
See more: Freed, Bordism: old and new.
Catalogue: ht-def-hopf-invariant. -/
def cubeSphere (n : ℕ) : PointedTopCat.{0} :=
  of (Cube.BoundaryQuot (Fin n)) (Cube.BoundaryQuot.base _)

/-- Data for the Hopf invariant on `π_{2n+1}(ΣSⁿ)`, `n = r + 1`: EHP maps of `Sⁿ` whose laws hold
in the Hopf degree `2n + 1`, at `π_{2n+1}(S^{n+1})` and `π_{2n+1}(S^{2n+1})`, for every `n` (for
`n ≥ 2` inside `k ≤ 3n - 2`; for `n = 1`, outside it, by James' integral EHP fibration
`Sⁿ → ΩS^{n+1} → ΩS^{2n+1}`, `n` odd); and the degree `π_{2n+1}(ΣSⁿ ∧ Sⁿ) ≅ ℤ` sending
`t ↦ [[t₀, …, t_{n-1}], t_n] ∧ [t_{n+1}, …, t_{2n}]` to `1`.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 324.
See more: Ranicki, Algebraic and Geometric Surgery, Definition 5.76; Proposition 5.78(iv) and proof;
Miller, Lectures on Algebraic Topology; Friedl, Algebraic topology I-VI.
Original citation: James, On the suspension sequence.
See more: Miller, Lectures on Algebraic Topology; Ranicki, Algebraic and Geometric Surgery, Definition
5.76; Friedl, Algebraic topology I-VI (after James, 1957), (n odd).
Catalogue: ht-def-hopf-invariant. -/
structure HopfInvariantData (r : ℕ) extends EHPSequence (cubeSphere (r + 1)) (r + 1) where
  /-- The degree `π_{2n+1}(ΣSⁿ ∧ Sⁿ) ≅ ℤ`. -/
  deg : HomotopyGroup (Fin (2 * r + 1 + 2)) (smashProduct (suspension.obj (cubeSphere (r + 1)))
    (cubeSphere (r + 1))).right (smashProduct (suspension.obj (cubeSphere (r + 1)))
    (cubeSphere (r + 1))).pt ≃* Multiplicative ℤ
  /-- The fundamental class has degree `1`. -/
  deg_fundamental (ι : Ω^ (Fin (2 * r + 1 + 2)) (smashProduct (suspension.obj (cubeSphere (r + 1)))
      (cubeSphere (r + 1))).right (smashProduct (suspension.obj (cubeSphere (r + 1)))
      (cubeSphere (r + 1))).pt)
    (hι : ∀ t, ι t = SmashProduct.mk (suspension.obj (cubeSphere (r + 1))).pt
      (cubeSphere (r + 1)).pt (Quot.mk _ (Cube.BoundaryQuot.mk fun i => t ⟨i, by
        have := i.2; omega⟩, t ⟨r + 1, by omega⟩))
      (Cube.BoundaryQuot.mk fun j => t ⟨r + 2 + j, by have := j.2; omega⟩)) :
    deg ⟦ι⟧ = Multiplicative.ofAdd 1
  /-- `H` is the Hopf invariant in the Hopf degree. -/
  H_hopf_eq_iff (a b) : H (2 * r + 1) a = b ↔ EHPSequence.IsHopfInvariant a b
  /-- Exactness at `π_{2n+1}(S^{n+1}) = π_{2n+1}(ΣSⁿ)`: `ker H = im E` in the Hopf degree. -/
  range_E_hopf : (E (2 * r + 1)).range = (H (2 * r + 1)).ker
  /-- Exactness at `π_{2n+1}(S^{2n+1}) = π_{2n+1}(ΣSⁿ ∧ Sⁿ)`: `ker P = im H` in the Hopf degree. -/
  range_H_hopf : (H (2 * r + 1)).range = (P (2 * r)).ker

/-- The *Hopf invariant* `π_{2n+1}(S^{n+1}) → ℤ`, `n = r + 1`: `H` followed by the degree.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 324.
See more: Ranicki, Algebraic and Geometric Surgery, Definition 5.76; Proposition 5.78(iv) and proof;
Miller, Lectures on Algebraic Topology; Friedl, Algebraic topology I-VI.
Catalogue: ht-def-hopf-invariant. -/
noncomputable def HopfInvariantData.hopfInvariant {r : ℕ} (D : HopfInvariantData r)
    (a : HomotopyGroup (Fin (2 * r + 1 + 2)) (suspension.obj (cubeSphere (r + 1))).right
      (suspension.obj (cubeSphere (r + 1))).pt) : ℤ :=
  Multiplicative.toAdd (D.deg (D.H (2 * r + 1) a))

end PointedTopCat
