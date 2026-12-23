import Canon.RepresentationTheory.GeometricLanglands.Whittaker.AdolescentCongruence

noncomputable section

open CategoryTheory HopfAlgebra WithConv

namespace AlgebraicGeometry.AdolescentCongruenceSanity

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {HN : Type*} [CommRing HN] [HopfAlgebra k HN] {HB : Type*} [CommRing HB] [HopfAlgebra k HB]

/-- `G(R) → G(S)` is injective for an injective `k`-algebra map `R → S`. -/
theorem pointsMap_injective {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (hφ : Function.Injective φ) : Function.Injective (pointsMap k H φ) := by
  intro a b h
  refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x => hφ ?_))
  have := congrArg (fun u : Points k H S => ofConv (u : WithConv (H →ₐ[k] S)) x) h
  simpa [pointsMap] using this

/-- `t ↦ s²` is injective on Laurent series. -/
theorem expandTwo_injective : Function.Injective (LaurentSeries.expandTwoAlgHom k) :=
  fun _ _ h => HahnSeries.embDomain_injective
    (f := ⟨⟨AddMonoidHom.mulLeft (2 : ℤ), fun a b h => by have h' : 2 * a = 2 * b := h; omega⟩,
      fun {a b} => show 2 * a ≤ 2 * b ↔ a ≤ b by omega⟩) h

/-- The trivial subgroup scheme (`H → k`, the counit) has only the trivial point. -/
theorem comap_counit_range (R : Type*) [CommRing R] [Algebra k R] :
    (Points.comap k (Bialgebra.counitBialgHom k H) R).range = ⊥ := by
  have : Subsingleton (Points k k R) :=
    ⟨fun a b => Units.ext (WithConv.ofConv_injective (Subsingleton.elim _ _))⟩
  refine eq_bot_iff.mpr ?_
  rintro _ ⟨x, rfl⟩
  rw [Subsingleton.elim x 1, map_one]
  exact Subgroup.one_mem _

/-- Test (Raskin, Example 2.2.2): `I°_0 = G(O)`, whatever `N` and `2ρ̌`.
Catalogue: rt-def-adolescent-congruence-subgroups-i-n-loop-group. -/
theorem adolescentCongruenceSubgroup_zero (qN : H →ₐc[k] HN)
    (twoRhoCheck : H →ₐc[k] LaurentPolynomial k) :
    adolescentCongruenceSubgroup qN twoRhoCheck 0 = (ArcGroup.toLoopGroup k H k).range := by
  have hX : congruenceFiberProduct qN 0 = ⊤ := by
    have : Subsingleton (PowerSeries k ⧸ Ideal.span {(PowerSeries.X : PowerSeries k) ^ 0}) :=
      Ideal.Quotient.subsingleton_iff.mpr (by rw [pow_zero, Ideal.span_singleton_one])
    have : Subsingleton
        (Points k H (PowerSeries k ⧸ Ideal.span {(PowerSeries.X : PowerSeries k) ^ 0})) :=
      ⟨fun a b => Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => Subsingleton.elim _ _))⟩
    exact eq_top_iff.mpr fun g _ => Subgroup.mem_comap.mpr ⟨1, Subsingleton.elim _ _⟩
  ext g
  rw [adolescentCongruenceSubgroup, Subgroup.mem_comap, hX, ← MonoidHom.range_eq_map,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, pow_zero, map_one, MulAut.one_apply,
    Subgroup.mem_map_iff_mem (pointsMap_injective _ expandTwo_injective)]

/-- Agreement with the source's formula: when `ρ̌` is a cocharacter (`ρ̌(s²) = 2ρ̌(s)`),
`I°_n = Ad_{ρ̌(t)^{-n}}(G(O) ×_{G(O/t^n)} N(O/t^n))`, conjugation `g ↦ ρ̌(t)^{-n} g ρ̌(t)^n`.
Catalogue: rt-def-adolescent-congruence-subgroups-i-n-loop-group. -/
theorem adolescentCongruenceSubgroup_eq_map_conj (qN : H →ₐc[k] HN)
    (rhoCheck twoRhoCheck : H →ₐc[k] LaurentPolynomial k)
    (h : pointsMap k H (LaurentSeries.expandTwoAlgHom k) (AffineGrassmannian.tPow k H rhoCheck) =
      AffineGrassmannian.tPow k H twoRhoCheck) (n : ℕ) :
    adolescentCongruenceSubgroup qN twoRhoCheck n =
      ((congruenceFiberProduct qN n).map (ArcGroup.toLoopGroup k H k)).map
        (MulAut.conj (AffineGrassmannian.tPow k H rhoCheck ^ n)⁻¹).toMonoidHom := by
  ext g
  rw [adolescentCongruenceSubgroup, Subgroup.mem_comap, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, ← h, ← map_pow, MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul,
    Subgroup.mem_map_iff_mem (pointsMap_injective _ expandTwo_injective)]
  constructor
  · exact fun hx => Subgroup.mem_map.mpr
      ⟨_, hx, by rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group⟩
  · rintro ⟨x, hx, rfl⟩
    have hx' : x ∈ (congruenceFiberProduct qN n).map (ArcGroup.toLoopGroup k H k) := hx
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    convert hx' using 1
    group

/-- Degenerate case (Raskin's torus example): for `N` trivial and `2ρ̌ = 0` (`G = T`), `I°_n` is
the `n`-th congruence subgroup `ker(G(O) → G(O/t^n))`.
Catalogue: rt-def-adolescent-congruence-subgroups-i-n-loop-group. -/
theorem adolescentCongruenceSubgroup_torus (twoRhoCheck : H →ₐc[k] LaurentPolynomial k)
    (h : AffineGrassmannian.tPow k H twoRhoCheck = 1) (n : ℕ) :
    adolescentCongruenceSubgroup (Bialgebra.counitBialgHom k H) twoRhoCheck n =
      (pointsMap k H (Ideal.Quotient.mkₐ k
        (Ideal.span {(PowerSeries.X : PowerSeries k) ^ n}))).ker.map
        (ArcGroup.toLoopGroup k H k) := by
  have hN : congruenceFiberProduct (Bialgebra.counitBialgHom k H) n = (pointsMap k H
      (Ideal.Quotient.mkₐ k (Ideal.span {(PowerSeries.X : PowerSeries k) ^ n}))).ker := by
    rw [congruenceFiberProduct, comap_counit_range, MonoidHom.comap_bot]
  ext g
  rw [adolescentCongruenceSubgroup, Subgroup.mem_comap, hN, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, h, one_pow, map_one, MulAut.one_apply,
    Subgroup.mem_map_iff_mem (pointsMap_injective _ expandTwo_injective)]

/-- Degenerate case: for `N` trivial, `I°_∞ = N(K)` is the trivial subgroup.
Catalogue: rt-not-i-infinity-n. -/
theorem extendedAdolescentCongruenceSubgroup_top_trivial
    (twoRhoCheck : H →ₐc[k] LaurentPolynomial k) :
    extendedAdolescentCongruenceSubgroup (Bialgebra.counitBialgHom k H) twoRhoCheck ⊤ = ⊥ := by
  change (Points.comap k (Bialgebra.counitBialgHom k H) (LaurentSeries k)).range = ⊥
  exact comap_counit_range _

/-- `I°_∞ = N(K)` contains the arcs `N(O)`.
Catalogue: rt-not-i-infinity-n. -/
theorem subgroupArcs_le_extendedAdolescentCongruenceSubgroup_top (qN : H →ₐc[k] HN)
    (twoRhoCheck : H →ₐc[k] LaurentPolynomial k) :
    subgroupArcs qN ≤ extendedAdolescentCongruenceSubgroup qN twoRhoCheck ⊤ := by
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  change _ ∈ (Points.comap k qN (LaurentSeries k)).range
  exact MonoidHom.mem_range.mpr ⟨pointsMap k HN (LaurentSeries.ofPowerSeriesAlgHom k k) x,
    Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl))⟩

/-- Agreement at `n = ∞`: `ψ°_∞ = ψ` on `I°_∞ = N(K)`, so `Whit_{≤∞}` is twisted by the Whittaker
character itself.
Catalogue: rt-def-adolescent-whittaker-category. -/
theorem adolescentWhittakerCharacter_top (qN : H →ₐc[k] HN) (qB : H →ₐc[k] HB)
    (twoRhoCheck : H →ₐc[k] LaurentPolynomial k) (ψ : subgroupLoops qN →* Multiplicative k)
    (ψ' : AdolescentWhittakerCharacter qN qB twoRhoCheck ψ ⊤) :
    (ψ'.toHom : subgroupLoops qN →* Multiplicative k) = ψ :=
  MonoidHom.ext fun g => ψ'.eq_whittaker g.1 g.2 g.2

/-- Test (Raskin, Remark 2.4.3): `ψ°_0 = 1`, so `Whit_{≤0}(C) = C^{G(O)}` is untwisted, when `ψ`
has conductor `0` (trivial on `N(K) ∩ G(O)`) and `G(O)` is generated by `N(K) ∩ G(O)` and `B^-(O)`
(both true for the source's split reductive `G`).
Catalogue: rt-def-adolescent-whittaker-category. -/
theorem adolescentWhittakerCharacter_zero_eq_one (qN : H →ₐc[k] HN) (qB : H →ₐc[k] HB)
    (twoRhoCheck : H →ₐc[k] LaurentPolynomial k) (ψ : subgroupLoops qN →* Multiplicative k)
    (hψ : ∀ g (hN : g ∈ subgroupLoops qN), g ∈ (ArcGroup.toLoopGroup k H k).range → ψ ⟨g, hN⟩ = 1)
    (hgen : (ArcGroup.toLoopGroup k H k).range ≤ Subgroup.closure
      (((subgroupLoops qN ⊓ (ArcGroup.toLoopGroup k H k).range : Subgroup _) : Set _) ∪
        subgroupArcs qB))
    (ψ' : AdolescentWhittakerCharacter qN qB twoRhoCheck ψ ((0 : ℕ) : ℕ∞)) :
    ψ'.toHom = 1 := by
  have hI : extendedAdolescentCongruenceSubgroup qN twoRhoCheck ((0 : ℕ) : ℕ∞) =
      (ArcGroup.toLoopGroup k H k).range :=
    adolescentCongruenceSubgroup_zero qN twoRhoCheck
  have hle : Subgroup.closure
      (((subgroupLoops qN ⊓ (ArcGroup.toLoopGroup k H k).range : Subgroup _) : Set _) ∪
        subgroupArcs qB) ≤ ψ'.toHom.ker.map (Subgroup.subtype _) := by
    rw [Subgroup.closure_le]
    rintro x (⟨hN, hO⟩ | hB)
    · have hx : x ∈ extendedAdolescentCongruenceSubgroup qN twoRhoCheck ((0 : ℕ) : ℕ∞) := by
        rw [hI]; exact hO
      exact ⟨⟨x, hx⟩, (ψ'.eq_whittaker x hN hx).trans (hψ x hN hO), rfl⟩
    · have hx : x ∈ extendedAdolescentCongruenceSubgroup qN twoRhoCheck ((0 : ℕ) : ℕ∞) := by
        rw [hI]; exact Subgroup.map_le_range _ _ hB
      exact ⟨⟨x, hx⟩, ψ'.eq_one_of_opposite x hB hx, rfl⟩
  ext ⟨g, hg⟩
  have hg' : g ∈ (ArcGroup.toLoopGroup k H k).range := by rw [← hI]; exact hg
  obtain ⟨y, hy, hyg⟩ := hle (hgen hg')
  have : y = ⟨g, hg⟩ := Subtype.ext hyg
  subst this
  simpa using hy

end AlgebraicGeometry.AdolescentCongruenceSanity
