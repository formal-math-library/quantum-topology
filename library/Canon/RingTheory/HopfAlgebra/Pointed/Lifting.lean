import Canon.RingTheory.HopfAlgebra.Nichols.CartanType
import Mathlib.Combinatorics.Quiver.ConnectedComponent

noncomputable section

open TensorProduct

namespace Matrix.CartanRealization

variable {ι Γ k : Type*} [CommGroup Γ] [Field k] {a : Matrix ι ι ℤ}

/-- The vertices `i`, `j` are linkable: `i ≁ j` (5.16), `gᵢgⱼ ≠ 1` (5.17) and `χᵢχⱼ = ε` (5.18).
See more: andruskiewitsch-schneider-pointed-hopf, Definition 5.3.
Catalogue: rt-def-linkable-vertices. -/
def IsLinkable (D : a.CartanRealization Γ k) (i j : ι) : Prop :=
  ¬(SimpleGraph.fromRel fun i j => a i j ≠ 0).Reachable i j ∧ D.g i * D.g j ≠ 1 ∧
    D.χ i * D.χ j = 1

/-- A linking datum `(λᵢⱼ)`: scalars with `λᵢⱼ = 0` unless `i < j` and `i`, `j` are linkable
(in particular `i ≁ j`); `λᵢⱼ` is arbitrary on linkable pairs.
See more: andruskiewitsch-schneider-pointed-hopf, p. 40, prose (unnumbered).
Catalogue: rt-def-linking-datum. -/
structure LinkingDatum {θ : ℕ} {a : Matrix (Fin θ) (Fin θ) ℤ} (D : a.CartanRealization Γ k) where
  /-- The scalars `λᵢⱼ`. -/ scalar : Fin θ → Fin θ → k
  /-- Their support. -/ scalar_eq_zero : ∀ i j, ¬(i < j ∧ D.IsLinkable i j) → scalar i j = 0

/-- The vertices `i`, `j` are linked by the linking datum: `λᵢⱼ ≠ 0` (read symmetrically).
See more: andruskiewitsch-schneider-pointed-hopf, p. 40, prose (unnumbered).
Catalogue: rt-def-linking-datum. -/
def LinkingDatum.IsLinked {θ : ℕ} {a : Matrix (Fin θ) (Fin θ) ℤ} {D : a.CartanRealization Γ k}
    (L : D.LinkingDatum) (i j : Fin θ) : Prop :=
  L.scalar i j ≠ 0 ∨ L.scalar j i ≠ 0

/-- The Yetter–Drinfeld module `V` over `k[Γ]` of `(gᵢ, χᵢ)`: `ι →₀ k` with basis
`xᵢ ∈ V_{gᵢ}^{χᵢ}`, i.e. `δ(xᵢ) = gᵢ ⊗ xᵢ` and `h·xᵢ = χᵢ(h)xᵢ`.
See more: andruskiewitsch-schneider-pointed-hopf, Definition 5.4.
Catalogue: rt-def-linking-datum-finite-cartan-type. -/
def yetterDrinfeldModule (D : a.CartanRealization Γ k) :
    YetterDrinfeldModule k (MonoidAlgebra k Γ) (ι →₀ k) where
  coact := Finsupp.lsum k fun i =>
    TensorProduct.mk k (MonoidAlgebra k Γ) (ι →₀ k) (MonoidAlgebra.single (D.g i) 1) ∘ₗ
      Finsupp.lsingle i
  coassoc := by
    ext i
    simp [MonoidAlgebra.isGroupLikeElem_single_one, IsGroupLikeElem.comul_eq_tmul_self]
  counit_coact := by
    ext i
    simp [MonoidAlgebra.isGroupLikeElem_single_one, IsGroupLikeElem.counit_eq_one]
  act := MonoidAlgebra.lift k (Module.End k (ι →₀ k)) Γ
    { toFun := fun h => Finsupp.lsum k fun i => (D.χ i h : k) • Finsupp.lsingle i
      map_one' := by ext; simp
      map_mul' := fun h h' => by ext; simp [mul_comm] }
  coact_act := by
    ext h i
    simp [MonoidAlgebra.isGroupLikeElem_single_one, IsGroupLikeElem.comul_eq_tmul_self,
      MonoidAlgebra.antipode_single, mul_inv_cancel_comm]

end Matrix.CartanRealization

/-- A linking datum of finite Cartan type for the finite abelian group `Γ`: a finite Cartan matrix
`(aᵢⱼ)`, a realization `(gᵢ, χᵢ)` of it (5.1) with `χᵢ(gᵢ) ≠ 1`, all `ord χⱼ(gᵢ)` odd (5.5),
`ord χᵢ(gᵢ)` prime to `3` on the `G₂` components (5.6), and a linking datum `(λᵢⱼ)`.
Here `k` is any field: A–S's standing assumption that `k` is algebraically closed of
characteristic 0 is not imposed.
See more: andruskiewitsch-schneider-pointed-hopf, Definition 5.4.
Catalogue: rt-def-linking-datum-finite-cartan-type. -/
structure LinkingDatumOfFiniteCartanType {θ : ℕ} (a : Matrix (Fin θ) (Fin θ) ℤ) (Γ k : Type*)
    [CommGroup Γ] [Field k] extends a.CartanRealization Γ k where
  /-- `Γ` is finite. -/ finite : Finite Γ
  /-- `(aᵢⱼ)` is a generalized Cartan matrix, -/ cartan : a.IsGeneralizedCartan
  /-- of finite type. -/ cartan_det_pos :
    ∀ s : Finset (Fin θ), 0 < (a.submatrix ((↑) : s → Fin θ) (↑)).det
  /-- `χᵢ(gᵢ) ≠ 1`. -/ ne_one : ∀ i, χ i (g i) ≠ 1
  /-- (5.5). -/ odd_orderOf : ∀ i j, Odd (orderOf (χ j (g i)))
  /-- (5.6): `aᵢⱼaⱼᵢ = 3` only in a component of type `G₂`. -/ coprime_three :
    ∀ i j, a i j * a j i = 3 → (orderOf (χ i (g i))).Coprime 3
  /-- The linking datum `(λᵢⱼ)`. -/ linking : toCartanRealization.LinkingDatum

namespace LinkingDatumOfFiniteCartanType

variable {θ : ℕ} {a : Matrix (Fin θ) (Fin θ) ℤ} {Γ k : Type*} [CommGroup Γ] [Field k]
  {J F M N : Type*} [Field F] [CharZero F] [AddCommGroup M] [Module F M] [AddCommGroup N]
  [Module F N] {P : RootPairing J F M N} [P.IsCrystallographic] [Finite J] [P.IsRootSystem]
  [P.IsReduced] {q₀ : Matrix (Fin θ) (Fin θ) k} {b : P.Base} {e : b.support ≃ Fin θ}

/-- The relations of `u(D)` on the free algebra on `aᵢ` (`Sum.inl i`) and `h ∈ Γ` (`Sum.inr h`):
`h₁ = 1`, `hh' = (hh')` ((5.7)–(5.8)); `haᵢ = χᵢ(h)aᵢh` (5.9); `a_α^(N_α) = 0` for `α ∈ Φ⁺`, with
`a_α` the bracketing `L.word α` in the `aᵢ` for `qᵢⱼ = χⱼ(gᵢ)` (5.10); `ad_c(aᵢ)^(1−aᵢⱼ)(aⱼ) = 0`
for `i ≠ j`, `i ∼ j` (5.11); `aᵢaⱼ − χⱼ(gᵢ)aⱼaᵢ = λᵢⱼ(1 − gᵢgⱼ)` for `i < j`, `i ≁ j` (5.14).
See more: andruskiewitsch-schneider-pointed-hopf, p. 40, prose (unnumbered, immediately after
Definition 5.4).
Catalogue: rt-def-u-pointed-hopf-algebra-linking-datum. -/
def Rel (D : LinkingDatumOfFiniteCartanType a Γ k) (L : LusztigRootVectors q₀ a b e)
    (u v : FreeAlgebra k (Fin θ ⊕ Γ)) : Prop :=
  let A := fun i => FreeAlgebra.ι k (Sum.inl i : Fin θ ⊕ Γ)
  let h := fun g => FreeAlgebra.ι k (Sum.inr g : Fin θ ⊕ Γ)
  let r := (SimpleGraph.fromRel fun i j => a i j ≠ 0).Reachable
  let q := D.toCartanRealization.braidingMatrix
  (u = h 1 ∧ v = 1) ∨ (∃ g g', u = h g * h g' ∧ v = h (g * g')) ∨
    (∃ g i, u = h g * A i ∧ v = (D.χ i g : k) • (A i * h g)) ∨
    (∃ α, u = (L.word α).braidedBracket q A ^ orderOf (q.diagonalChar (L.root α) (L.root α)) ∧
      v = 0) ∨
    (∃ i j, i ≠ j ∧ r i j ∧ v = 0 ∧ u = ((FreeMagma.of i * ·)^[(1 - a i j).toNat]
      (FreeMagma.of j)).braidedBracket q A) ∨
    (∃ i j, i < j ∧ ¬r i j ∧ u = A i * A j - (D.χ j (D.g i) : k) • (A j * A i) ∧
      v = D.linking.scalar i j • (1 - h (D.g i * D.g j)))

/-- The algebra `u(D)`, generated by `aᵢ` and the `h ∈ Γ` subject to `Rel`, for the root vectors
`L`. The source defines a Hopf algebra, with the coproduct in which `h` is group-like (5.12) and
`aᵢ` is skew-primitive (5.13); only its algebra is formed here. The source has no `L` in its
notation because it chooses the iterated braided commutators that present Lusztig's root vectors
once (p. 36). That other choices give the same algebra is not proved here.
See more: andruskiewitsch-schneider-pointed-hopf, p. 40, prose (unnumbered, immediately after
Definition 5.4).
Catalogue: rt-def-u-pointed-hopf-algebra-linking-datum. -/
abbrev SmallEnveloping (D : LinkingDatumOfFiniteCartanType a Γ k)
    (L : LusztigRootVectors q₀ a b e) :=
  RingQuot (D.Rel L)

end LinkingDatumOfFiniteCartanType

/-- A Yetter–Drinfeld module `V` over `k[Γ]` is link-indecomposable: `Γ` is generated by the `g`
with `V_g ≠ 0`, where `V_g = {v | δ(v) = g ⊗ v}`.
See more: andruskiewitsch-schneider-pointed-hopf, Definition 3.16.
Catalogue: rt-def-link-indecomposable-yetter-drinfeld-module. -/
def YetterDrinfeldModule.IsLinkIndecomposable {k Γ V : Type*} [CommRing k] [Group Γ]
    [AddCommGroup V] [Module k V] (Y : YetterDrinfeldModule k (MonoidAlgebra k Γ) V) : Prop :=
  Subgroup.closure {g | ∃ v : V, v ≠ 0 ∧ Y.coact v = MonoidAlgebra.single g (1 : k) ⊗ₜ[k] v} = ⊤

/-- A pointed Hopf algebra `A` is link-indecomposable: its quiver (vertices `G(A)`, an arrow
`h → g` iff `P_{g,h}(A) ≠ k(g − h)`) is connected as an undirected graph.
See more: andruskiewitsch-schneider-pointed-hopf, p. 32, prose, [M2].
Catalogue: rt-def-link-indecomposable-hopf-algebra. -/
def HopfAlgebra.IsLinkIndecomposable (k A : Type*) [Field k] [Ring A] [HopfAlgebra k A] : Prop :=
  HopfAlgebra.IsPointed k A ∧
    Subsingleton (Quiver.WeaklyConnectedComponent (Coalgebra.SkewPrimitiveQuiver k A))
