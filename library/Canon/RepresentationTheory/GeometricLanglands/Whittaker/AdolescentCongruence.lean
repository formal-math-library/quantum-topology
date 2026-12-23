import Canon.AlgebraicGeometry.AffineGrassmannian.LoopGroup.Iwahori

noncomputable section

open HopfAlgebra

/-- The `k`-algebra map `k((t)) → k((s))`, `t ↦ s²` (both `LaurentSeries k`): adjoining `t^{1/2}`.
See more: raskin-w-algebras-whittaker, §2.2, Definition 2.2.1.
Catalogue: rt-def-adolescent-congruence-subgroups-i-n-loop-group. -/
def LaurentSeries.expandTwoAlgHom (k : Type*) [CommRing k] :
    LaurentSeries k →ₐ[k] LaurentSeries k :=
  { HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (2 : ℤ))
      (fun a b h => by have h' : 2 * a = 2 * b := h; omega)
      (fun a b => show 2 * a ≤ 2 * b ↔ a ≤ b by omega) with
    commutes' := fun r => by
      rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
      exact HahnSeries.embDomainRingHom_C }

namespace AlgebraicGeometry

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {HN : Type*} [CommRing HN] [HopfAlgebra k HN] {HB : Type*} [CommRing HB] [HopfAlgebra k HB]

/-- The loops `Q(K) ⊆ G(K)` of a subgroup scheme `q : H → H_Q`, the image of `Q(k((t)))`; for `Q`
the unipotent radical `N` of the Borel this is `N(K)`.
See more: raskin-w-algebras-whittaker, §2.2, Notation 2.2.3.
Catalogue: rt-not-i-infinity-n. -/
def subgroupLoops (q : H →ₐc[k] HN) : Subgroup (LoopGroup k H k) :=
  (Points.comap k q (LaurentSeries k)).range

/-- The arcs `Q(O) ⊆ G(K)` of a subgroup scheme `q : H → H_Q`, the image of `Q(k[[t]])`; for `Q`
the opposite Borel `B^-` this is `B^-(O)`.
See more: raskin-w-algebras-whittaker, §2.4, Definition 2.4.1.
Catalogue: rt-def-adolescent-whittaker-category. -/
def subgroupArcs (q : H →ₐc[k] HB) : Subgroup (LoopGroup k H k) :=
  (Points.comap k q (PowerSeries k)).range.map (ArcGroup.toLoopGroup k H k)

/-- `G(O) ×_{G(O/t^n)} N(O/t^n) ⊆ G(O)`: the arcs whose reduction modulo `t^n` lies in `N(O/t^n)`.
See more: raskin-w-algebras-whittaker, §2.2, Definition 2.2.1.
Catalogue: rt-def-adolescent-congruence-subgroups-i-n-loop-group. -/
def congruenceFiberProduct (qN : H →ₐc[k] HN) (n : ℕ) : Subgroup (ArcGroup k H k) :=
  (Points.comap k qN (PowerSeries k ⧸ Ideal.span {PowerSeries.X ^ n})).range.comap
    (pointsMap k H (Ideal.Quotient.mkₐ k (Ideal.span {PowerSeries.X ^ n})))

/-- The adolescent congruence subgroup `I°_n = Ad_{-nρ̌(t)}(G(O) ×_{G(O/t^n)} N(O/t^n)) ⊆ G(K)`:
the `g` with `ρ̌(t)^n g ρ̌(t)^{-n}` in the fibre product, computed as `2ρ̌(s)^n g 2ρ̌(s)^{-n}` in
`G(k((s)))`, `t = s²`, from the cocharacter `twoRhoCheck = 2ρ̌`.
See more: raskin-w-algebras-whittaker, §2.2, Definition 2.2.1.
Catalogue: rt-def-adolescent-congruence-subgroups-i-n-loop-group. -/
def adolescentCongruenceSubgroup (qN : H →ₐc[k] HN)
    (twoRhoCheck : H →ₐc[k] LaurentPolynomial k) (n : ℕ) : Subgroup (LoopGroup k H k) :=
  (((congruenceFiberProduct qN n).map (ArcGroup.toLoopGroup k H k)).map
      (pointsMap k H (LaurentSeries.expandTwoAlgHom k))).comap
    ((MulAut.conj (AffineGrassmannian.tPow k H twoRhoCheck ^ n)).toMonoidHom.comp
      (pointsMap k H (LaurentSeries.expandTwoAlgHom k)))

/-- The family `I°_n`, `n ∈ ℕ∞`, extended by `I°_∞ := N(K)`.
See more: raskin-w-algebras-whittaker, §2.2, Notation 2.2.3.
Catalogue: rt-not-i-infinity-n. -/
def extendedAdolescentCongruenceSubgroup (qN : H →ₐc[k] HN)
    (twoRhoCheck : H →ₐc[k] LaurentPolynomial k) (n : ℕ∞) : Subgroup (LoopGroup k H k) :=
  @ENat.recTopCoe (fun _ => Subgroup (LoopGroup k H k)) (subgroupLoops qN)
    (adolescentCongruenceSubgroup qN twoRhoCheck) n

/-- The character `ψ° : I°_n → G_a` extending the Whittaker character `ψ` of `N(K)`: it agrees
with `ψ` on `N(K) ∩ I°_n` and is trivial on `B^-(O) ∩ I°_n` (`B^-` given by `qB`).
See more: raskin-w-algebras-whittaker, §2.4, Definition 2.4.1.
Catalogue: rt-def-adolescent-whittaker-category. -/
structure AdolescentWhittakerCharacter (qN : H →ₐc[k] HN) (qB : H →ₐc[k] HB)
    (twoRhoCheck : H →ₐc[k] LaurentPolynomial k) (ψ : subgroupLoops qN →* Multiplicative k)
    (n : ℕ∞) where
  /-- The homomorphism `ψ° : I°_n → G_a(k)`. -/
  toHom : extendedAdolescentCongruenceSubgroup qN twoRhoCheck n →* Multiplicative k
  /-- `ψ°` agrees with `ψ` on `N(K) ∩ I°_n`. -/
  eq_whittaker (g : LoopGroup k H k) (hN : g ∈ subgroupLoops qN)
    (hI : g ∈ extendedAdolescentCongruenceSubgroup qN twoRhoCheck n) : toHom ⟨g, hI⟩ = ψ ⟨g, hN⟩
  /-- `ψ°` is trivial on `B^-(O) ∩ I°_n`. -/
  eq_one_of_opposite (g : LoopGroup k H k) (hB : g ∈ subgroupArcs qB)
    (hI : g ∈ extendedAdolescentCongruenceSubgroup qN twoRhoCheck n) : toHom ⟨g, hI⟩ = 1

end AlgebraicGeometry
