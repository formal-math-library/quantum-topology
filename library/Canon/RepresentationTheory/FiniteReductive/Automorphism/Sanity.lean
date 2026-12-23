import Canon.RepresentationTheory.FiniteReductive.Automorphism
import Canon.RepresentationTheory.GeometricLanglands.AffineFlag
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Fin

noncomputable section

open Multiplicative HopfAlgebra ChevalleyGroup

namespace AutomorphismSanity

/-- Non-instance (as `SL_2 ≤ SL_2`, centre `μ_2` disconnected): `id` of `C_2` is not regular.
Catalogue: rt-con-regular-embedding. -/
theorem not_isRegularEmbedding_id_zmod2 :
    ¬ (MonoidHom.id (Multiplicative (ZMod 2))).IsRegularEmbedding := by
  rintro ⟨-, hdiv, -⟩
  obtain ⟨y, -, hy⟩ :=
    hdiv (ofAdd 1) (Subgroup.mem_center_iff.mpr fun _ => mul_comm _ _) 2 two_ne_zero
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  have hy2 : y ^ 2 = 1 := by rw [pow_two]; exact h2 (toAdd y)
  exact absurd (hy2.symm.trans hy) (by decide)

/-- Non-instance: `C_2 → 1` (divisible centre, `G̃ = i(G) Z(G̃)`) is not injective, so not regular.
Catalogue: rt-con-regular-embedding. -/
theorem not_isRegularEmbedding_toUnit :
    ¬ (1 : Multiplicative (ZMod 2) →* Unit).IsRegularEmbedding := fun h =>
  absurd (h.1 (a₁ := ofAdd 1) (a₂ := 1) rfl) (by decide)

/-- `Z(S_3) = 1`. -/
theorem center_perm_fin_three (z : Equiv.Perm (Fin 3)) (hz : z ∈ Subgroup.center _) : z = 1 := by
  have key : ∀ z : Equiv.Perm (Fin 3), (∀ g : Equiv.Perm (Fin 3), g * z = z * g) → z = 1 := by
    decide
  exact key z fun g => Subgroup.mem_center_iff.mp hz g

/-- Non-instance: `1 → S_3` is injective and `Z(S_3) = 1` is divisible, but `S_3 ≠ i(1) Z(S_3)`,
so it is not regular (only the clause `G̃ = i(G) Z(G̃)` excludes it).
Catalogue: rt-con-regular-embedding. -/
theorem not_isRegularEmbedding_unit_perm :
    ¬ (1 : Unit →* Equiv.Perm (Fin 3)).IsRegularEmbedding := by
  rintro ⟨-, -, hgen⟩
  obtain ⟨g, z, hz, h⟩ := hgen (Equiv.swap 0 1)
  rw [center_perm_fin_three z hz, MonoidHom.one_apply, mul_one] at h
  exact absurd h (by decide)

/-- Characterisation: `F̃` extends `F` on `k`-points, `F̃ ∘ i = i ∘ F`.
Catalogue: rt-con-regular-embedding. -/
theorem RegularEmbedding.pointsEnd_comap {k : Type*} [Field k] [IsAlgClosed k] {H H' : Type*}
    [CommRing H] [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H'] {ι X Y ι' X' Y' : Type*}
    [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]
    [Finite ι'] [AddCommGroup X'] [AddCommGroup Y'] [Module.Finite ℤ X'] [Module.Finite ℤ Y']
    (E : RegularEmbedding k H H' ι X Y ι' X' Y') (g : Points k H k) :
    pointsEnd E.target.frobenius k (pointsComap E.comorphism k g) =
      pointsComap E.comorphism k (pointsEnd E.source.frobenius k g) :=
  Units.ext <| WithConv.ofConv_injective <| by
    change (g.val.ofConv.comp (E.comorphism : H' →ₐ[k] H)).comp
        (E.target.frobenius : H' →ₐ[k] H') =
      (g.val.ofConv.comp (E.source.frobenius : H →ₐ[k] H)).comp (E.comorphism : H' →ₐ[k] H)
    rw [AlgHom.comp_assoc, E.frobenius_comp, AlgHom.comp_assoc]

/-- Characterisation (`ψ` surjective, a closed embedding): `G(R) → G̃(R)` is injective for every
`k`-algebra `R`; false without `surjective` (char 2: `SL₂ → PGL₂` on `k[ε]/ε²`-points).
Catalogue: rt-con-regular-embedding. -/
theorem RegularEmbedding.pointsComap_injective {k : Type*} [Field k] [IsAlgClosed k]
    {H H' : Type*} [CommRing H] [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H']
    {ι X Y ι' X' Y' : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
    [Module.Finite ℤ Y] [Finite ι'] [AddCommGroup X'] [AddCommGroup Y'] [Module.Finite ℤ X']
    [Module.Finite ℤ Y'] (E : RegularEmbedding k H H' ι X Y ι' X' Y') (R : Type*) [CommRing R]
    [Algebra k R] : Function.Injective (pointsComap E.comorphism R) := by
  intro f g h
  refine Units.ext <| WithConv.ofConv_injective <| AlgHom.ext fun y => ?_
  obtain ⟨y', rfl⟩ := E.surjective y
  exact congrArg (fun u : Points k H' R => u.val.ofConv y') h

/-- Agreement: `pointsComap` is `HopfAlgebra.Points.comap` (`GeometricLanglands.AffineFlag`).
Catalogue: rt-con-regular-embedding. -/
theorem pointsComap_eq_comap {k : Type*} [Field k] {H H' : Type*} [CommRing H] [HopfAlgebra k H]
    [CommRing H'] [HopfAlgebra k H'] (ψ : H' →ₐc[k] H) (R : Type*) [CommRing R] [Algebra k R] :
    pointsComap ψ R = Points.comap k ψ R :=
  rfl

section CentralProduct

variable {G : Type*} [Group G] {Z : Type*} [CommGroup Z] (ι : Subgroup.center G →* Z)

/-- Characterisation: in `G ×_{Z(G)} Z` a central `c ∈ Z(G)` is identified with `ι(c) ∈ Z`.
Catalogue: rt-con-regular-embedding-simply-connected-group-group-connected-cen. -/
theorem inl_eq_inr (c : Subgroup.center G) :
    CentralProduct.inl ι (c : G) = CentralProduct.inr ι (ι c) := by
  change (((c : G), (1 : Z)) : CentralProduct G ι) = (((1 : G), ι c) : G × Z)
  rw [QuotientGroup.eq]
  refine ⟨c⁻¹, Prod.ext ?_ ?_⟩ <;> simp

/-- Characterisation (the source's claim): for `Z` divisible (a torus) and `ι` injective,
`G → G ×_{Z(G)} Z` is a regular embedding.
Catalogue: rt-con-regular-embedding-simply-connected-group-group-connected-cen. -/
theorem inl_isRegularEmbedding (hι : Function.Injective ι)
    (hZ : ∀ z : Z, ∀ n : ℕ, n ≠ 0 → ∃ y, y ^ n = z) :
    (CentralProduct.inl ι).IsRegularEmbedding := by
  have hcen : ∀ x : Z, CentralProduct.inr ι x ∈ Subgroup.center (CentralProduct G ι) := by
    intro x
    refine Subgroup.mem_center_iff.mpr fun w => ?_
    obtain ⟨⟨g, y⟩, rfl⟩ := QuotientGroup.mk_surjective w
    change (((g, y) : G × Z) : CentralProduct G ι) * (((1 : G), x) : G × Z) =
      (((1 : G), x) : G × Z) * (((g, y) : G × Z) : CentralProduct G ι)
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one,
      one_mul, mul_comm y]
  refine ⟨(injective_iff_map_eq_one _).mpr fun g hg => ?_, fun z hz n hn => ?_, fun w => ?_⟩
  · obtain ⟨c, hc⟩ := (QuotientGroup.eq_one_iff ((g, (1 : Z)) : G × Z)).mp hg
    have h1 : (c : G) = g := congrArg Prod.fst hc
    have h2 : (ι c)⁻¹ = 1 := congrArg Prod.snd hc
    have hc1 : c = 1 := hι ((inv_eq_one.mp h2).trans (map_one ι).symm)
    simpa [hc1] using h1.symm
  · obtain ⟨⟨g, x⟩, rfl⟩ := QuotientGroup.mk_surjective z
    have hg : g ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun h => by
      have e := Subgroup.mem_center_iff.mp hz (CentralProduct.inl ι h)
      change (((h, (1 : Z)) : G × Z) : CentralProduct G ι) * ((g, x) : G × Z) =
        ((g, x) : G × Z) * (((h, (1 : Z)) : G × Z) : CentralProduct G ι) at e
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, one_mul,
        mul_one, QuotientGroup.eq] at e
      obtain ⟨c, hc⟩ := e
      have h2 : (ι c)⁻¹ = x⁻¹ * x := congrArg Prod.snd hc
      rw [inv_mul_cancel, inv_eq_one, ← map_one ι] at h2
      have h1 : (c : G) = (h * g)⁻¹ * (g * h) := congrArg Prod.fst hc
      rw [hι h2] at h1
      exact inv_mul_eq_one.mp h1.symm
    have e : (((g, x) : G × Z) : CentralProduct G ι) = CentralProduct.inr ι (ι ⟨g, hg⟩ * x) := by
      rw [map_mul, ← inl_eq_inr ι ⟨g, hg⟩]
      change _ = (((g, (1 : Z)) : G × Z) : CentralProduct G ι) * (((1 : G), x) : G × Z)
      rw [← QuotientGroup.mk_mul, Prod.mk_mul_mk, mul_one, one_mul]
    obtain ⟨y, hy⟩ := hZ (ι ⟨g, hg⟩ * x) n hn
    exact ⟨CentralProduct.inr ι y, hcen y, by rw [← map_pow, hy, e]⟩
  · obtain ⟨⟨g, x⟩, rfl⟩ := QuotientGroup.mk_surjective w
    refine ⟨g, CentralProduct.inr ι x, hcen x, ?_⟩
    change _ = (((g, (1 : Z)) : G × Z) : CentralProduct G ι) * (((1 : G), x) : G × Z)
    rw [← QuotientGroup.mk_mul, Prod.mk_mul_mk, mul_one, one_mul]

/-- Characterisation: the extension of `(σ, τ)` restricts to `σ` on `G`.
Catalogue: rt-con-extension-f-0-g. -/
theorem map_inl (σ : G →* G) (τ : Z →* Z)
    (h) (g : G) :
    CentralProduct.map ι σ τ h (CentralProduct.inl ι g) = CentralProduct.inl ι (σ g) := by
  simp [CentralProduct.map, CentralProduct.inl]

/-- Characterisation: the extension of `(σ, τ)` acts on the torus `Z` by `τ` (`x ↦ x^p` for `F_0`).
Catalogue: rt-con-extension-f-0-g. -/
theorem map_inr (σ : G →* G) (τ : Z →* Z)
    (h) (x : Z) :
    CentralProduct.map ι σ τ h (CentralProduct.inr ι x) = CentralProduct.inr ι (τ x) := by
  simp [CentralProduct.map, CentralProduct.inr]

end CentralProduct

section Diagonal

variable {G G' : Type*} [Group G] [Group G']

/-- Characterisation: for `F̃ ∘ i = i ∘ F`, inner automorphisms of `G^F` are diagonal.
Catalogue: rt-not-diagonal-automorphisms-finite-group-lie-type. -/
theorem conj_mem_diagonalAutomorphisms (i : G →* G') (F : G →* G) (F' : G' →* G')
    (h : ∀ g, F' (i g) = i (F g)) (g : F.eqLocus (MonoidHom.id G)) :
    MulAut.conj g ∈ i.diagonalAutomorphisms F F' :=
  Subgroup.subset_closure ⟨i g, by rw [h]; exact congrArg i g.2, fun x => by simp⟩

/-- A 3-cycle in `S_3`. -/
abbrev cyc : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

/-- `n ↦ c^n`, `ℤ → S_3`. -/
abbrev cycHom : Multiplicative ℤ →* Equiv.Perm (Fin 3) := zpowersHom _ cyc

/-- Non-instance: with `F̃ = ` conjugation by `c`, `G̃^{F̃} = A_3` induces nothing on `ℤ`, so
inversion (induced by the non-`F̃`-fixed transpositions) is not diagonal.
Catalogue: rt-not-diagonal-automorphisms-finite-group-lie-type. -/
theorem inv_not_mem_diagonalAutomorphisms :
    MulEquiv.inv _ ∉ cycHom.diagonalAutomorphisms (MonoidHom.id _)
      (MulAut.conj cyc).toMonoidHom := by
  let K : Subgroup (MulAut ((MonoidHom.id (Multiplicative ℤ)).eqLocus (MonoidHom.id _))) :=
    { carrier := {σ | ∀ g, cycHom (σ g : Multiplicative ℤ) = cycHom g}
      one_mem' := fun _ => rfl
      mul_mem' := fun {σ τ} hσ hτ g => (hσ (τ g)).trans (hτ g)
      inv_mem' := fun {σ} hσ g => by simpa using (hσ (σ⁻¹ g)).symm }
  have hle : cycHom.diagonalAutomorphisms (MonoidHom.id _) (MulAut.conj cyc).toMonoidHom ≤ K := by
    refine (Subgroup.closure_le K).mpr ?_
    rintro σ ⟨x, hx, hσ⟩ g
    change cyc * x * cyc⁻¹ = x at hx
    have hc : Commute cyc x := mul_inv_eq_iff_eq_mul.mp hx
    have hcn : Commute x (cycHom (g : Multiplicative ℤ)) := by
      rw [zpowersHom_apply]; exact (hc.zpow_left _).symm
    change cycHom (σ g : Multiplicative ℤ) = cycHom g
    rw [hσ g, hcn.eq, mul_inv_cancel_right]
  intro hmem
  have := hle hmem ⟨ofAdd 1, rfl⟩
  change cycHom (ofAdd 1)⁻¹ = cycHom (ofAdd 1) at this
  rw [map_inv, zpowersHom_apply, toAdd_ofAdd, zpow_one] at this
  exact absurd this (by decide)

/-- `Z_F = Z` for `F = id` on `Z = C_3` (`[Z, F] = 1`); fails for `[Z, F] = {z F(z)}`.
Catalogue: rt-not-diagonal-automorphisms-finite-group-lie-type. -/
theorem card_cofixedPoints_id :
    Nat.card (MonoidHom.id (Multiplicative (ZMod 3))).cofixedPoints = 3 := by
  change Nat.card (_ ⧸ (MonoidHom.id (Multiplicative (ZMod 3)) /
    MonoidHom.id (Multiplicative (ZMod 3))).range) = 3
  rw [div_self', MonoidHom.range_one]
  change (⊥ : Subgroup (Multiplicative (ZMod 3))).index = 3
  rw [Subgroup.index_bot]
  simp [Nat.card_eq_fintype_card]

/-- Characterisation (the notion's `|Z(G)^F| = |Z(G)/[Z(G),F]|`): for finite `A`, `|A^F| = |A_F|`;
fails for `A_F := A ⧸ ⊥` (`F = 1` on `C_3`: `|A^F| = 1`).
Catalogue: rt-not-diagonal-automorphisms-finite-group-lie-type. -/
theorem card_eqLocus_eq_card_cofixedPoints {A : Type*} [CommGroup A] [Finite A] (F : A →* A) :
    Nat.card (F.eqLocus (MonoidHom.id A)) = Nat.card F.cofixedPoints := by
  have hker : (F / MonoidHom.id A).ker = F.eqLocus (MonoidHom.id A) := by
    ext a
    simp only [MonoidHom.mem_ker, MonoidHom.div_apply, MonoidHom.id_apply, div_eq_one]
    rfl
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (F / MonoidHom.id A).range
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (F / MonoidHom.id A).ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange (F / MonoidHom.id A)).toEquiv] at h2
  have hpos : 0 < Nat.card (F / MonoidHom.id A).range := Nat.card_pos
  rw [← hker]
  change _ = Nat.card (A ⧸ (F / MonoidHom.id A).range)
  nlinarith [h1, h2, mul_comm (Nat.card (F / MonoidHom.id A).range)
    (Nat.card (F / MonoidHom.id A).ker)]

/-- Characterisation: `L⁻¹(1) = G^F` (the source's `G^F = L⁻¹(1)`).
Catalogue: rt-not-overgroup-g-diagonal-automorphisms. -/
theorem langPreimage_bot (F : G →* G) :
    F.langPreimage ⊥ bot_le = F.eqLocus (MonoidHom.id G) := by
  ext g
  change g⁻¹ * F g ∈ (⊥ : Subgroup G) ↔ F g = g
  rw [Subgroup.mem_bot, inv_mul_eq_one, eq_comm]

/-- Characterisation: `L⁻¹(Z)` is monotone in `Z`, so `G^F ≤ L⁻¹(Z) ≤ G♭` for central `Z`.
Catalogue: rt-not-overgroup-g-diagonal-automorphisms. -/
theorem langPreimage_mono (F : G →* G) {Z₁ Z₂ : Subgroup G} (h₁ : Z₁ ≤ Subgroup.center G)
    (h₂ : Z₂ ≤ Subgroup.center G) (h : Z₁ ≤ Z₂) :
    F.langPreimage Z₁ h₁ ≤ F.langPreimage Z₂ h₂ := fun _ hg => h hg

/-- Characterisation: `G^F = L⁻¹(1) ≤ G♭ = L⁻¹(Z(G))`.
Catalogue: rt-not-overgroup-g-diagonal-automorphisms. -/
theorem eqLocus_le_diagonalOvergroup (F : G →* G) :
    F.eqLocus (MonoidHom.id G) ≤ F.diagonalOvergroup := fun g hg => by
  change g⁻¹ * F g ∈ Subgroup.center G
  rw [show F g = g from hg, inv_mul_cancel]
  exact (Subgroup.center G).one_mem

/-- For `G = C_2` (so `Z(G) = G`) and `F = 1`, `G♭ = G` while `G^F = 1`.
Catalogue: rt-not-overgroup-g-diagonal-automorphisms. -/
theorem mem_diagonalOvergroup_one :
    (ofAdd 1 : Multiplicative (ZMod 2)) ∈ (1 : Multiplicative (ZMod 2) →* _).diagonalOvergroup ∧
      (ofAdd 1 : Multiplicative (ZMod 2)) ∉
        (1 : Multiplicative (ZMod 2) →* _).eqLocus (MonoidHom.id _) :=
  ⟨Subgroup.mem_center_iff.mpr fun _ => mul_comm _ _,
    fun h => absurd (show (1 : Multiplicative (ZMod 2)) = ofAdd 1 from h) (by decide)⟩

/-- Characterisation: restricting to `G♭` and then to `G^F ≤ G♭` is `restrictFixed`.
Catalogue: rt-not-overgroup-g-diagonal-automorphisms. -/
theorem restrictDiagonalOvergroup_apply_of_mem_eqLocus (F : G →* G) (σ : F.commutingAut)
    {g : G} (hg : g ∈ F.eqLocus (MonoidHom.id G)) :
    (F.restrictDiagonalOvergroup σ ⟨g, eqLocus_le_diagonalOvergroup F hg⟩ : G) =
      (F.restrictFixed σ ⟨g, hg⟩ : G) :=
  rfl

/-- `F` itself (when bijective) acts on `G♭` by `g ↦ g L(g) = F(g)`.
Catalogue: rt-not-overgroup-g-diagonal-automorphisms. -/
theorem restrictDiagonalOvergroup_self (F : G →* G) (σ : F.commutingAut) (h : ∀ g, σ.1 g = F g)
    (g : F.diagonalOvergroup) :
    (F.restrictDiagonalOvergroup σ g : G) = g * F.langMap g := by
  change σ.1 g = _
  rw [h, MonoidHom.langMap, mul_inv_cancel_left]

end Diagonal

section FieldGraph

variable {F : Type*} [Field F] {l : ℕ} {Φ : Set (Fin l → ℤ)} {Δ : Fin l → Fin l → ℤ}
  {G : Type*} [Group G] (S : System F Φ Δ G)

/-- Degenerate: the identity is a graph automorphism (trivial diagram symmetry).
Catalogue: rt-def-group-e-graph-field-automorphisms. -/
theorem isGraphAutomorphism_one : S.IsGraphAutomorphism 1 :=
  ⟨1, fun _ => Iff.rfl, fun _ _ _ => rfl⟩

/-- Characterisation: the permutation `π` realising `σ` on `x_{Δ_i}(t) ↦ x_{Δ_{π i}}(t)` preserves
the Dynkin edges (`Δ_i + Δ_j ∈ Φ ↔ Δ_{π i} + Δ_{π j} ∈ Φ`).
Catalogue: rt-def-group-e-graph-field-automorphisms. -/
theorem IsGraphAutomorphism.exists_perm {σ : MulAut G} (h : S.IsGraphAutomorphism σ) :
    ∃ π : Equiv.Perm (Fin l), (∀ i j, Δ i + Δ j ∈ Φ ↔ Δ (π i) + Δ (π j) ∈ Φ) ∧
      ∀ i (t : F), σ (S.x (Δ i) (ofAdd t)) = S.x (Δ (π i)) (ofAdd t) := by
  obtain ⟨π, hπ, hσ⟩ := h
  have key (f : Fin l → Fin l → ℤ) (a : Fin l) :
      ∑ k, (Pi.single a 1 : Fin l → ℤ) k • f k = f a := by
    rw [Fintype.sum_eq_single a fun k hk => by rw [Pi.single_apply, if_neg hk, zero_smul],
      Pi.single_eq_same, one_smul]
  refine ⟨π, fun i j => ?_, fun i t => ?_⟩
  · have := hπ (Pi.single i 1 + Pi.single j 1)
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, key] at this
    exact this
  · simpa only [Units.val_one, one_smul] using hσ i 1 t

/-- Characterisation: the graph automorphisms form a group (closed under `σ τ⁻¹`, with `π_σ π_τ⁻¹`).
Catalogue: rt-def-group-e-graph-field-automorphisms. -/
theorem IsGraphAutomorphism.mul_inv {σ τ : MulAut G} (hσ : S.IsGraphAutomorphism σ)
    (hτ : S.IsGraphAutomorphism τ) : S.IsGraphAutomorphism (σ * τ⁻¹) := by
  obtain ⟨π, hπ, hσ⟩ := hσ
  obtain ⟨ρ, hρ, hτ⟩ := hτ
  refine ⟨π * ρ⁻¹, fun c => ?_, fun i ε t => ?_⟩
  · have e₁ : ∑ i, c i • Δ i = ∑ j, c (ρ j) • Δ (ρ j) := (Equiv.sum_comp ρ fun i => c i • Δ i).symm
    have e₂ : ∑ i, c i • Δ ((π * ρ⁻¹) i) = ∑ j, c (ρ j) • Δ (π j) := by
      rw [← Equiv.sum_comp ρ]
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    rw [e₁, e₂]
    exact (hρ (c ∘ ρ)).symm.trans (hπ (c ∘ ρ))
  · have h := hτ (ρ.symm i) ε t
    rw [Equiv.apply_symm_apply] at h
    rw [MulAut.mul_apply, ← h, MulAut.inv_apply, MulEquiv.symm_apply_apply, hσ,
      Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

/-- Characterisation: `F_p ∈ E(G)`.
Catalogue: rt-def-group-e-graph-field-automorphisms. -/
theorem mem_fieldGraphAut_of_isStandardFrobenius (σ : MulAut G)
    (h : S.IsStandardFrobenius σ.toMonoidHom) : σ ∈ S.fieldGraphAut :=
  Subgroup.subset_closure (Or.inl h)

/-- Characterisation: every graph automorphism lies in `E(G)`.
Catalogue: rt-def-group-e-graph-field-automorphisms. -/
theorem mem_fieldGraphAut_of_isGraphAutomorphism {σ : MulAut G} (h : S.IsGraphAutomorphism σ) :
    σ ∈ S.fieldGraphAut :=
  Subgroup.subset_closure (Or.inr h)

/-- Characterisation (upper side of ⸤generated by⸥): if `F_p` and every graph automorphism commute
with `Fr`, then `E(G) ≤ C_{Aut(G)}(Fr)`; false for `E(G) := ⊤`.
Catalogue: rt-def-group-e-graph-field-automorphisms. -/
theorem fieldGraphAut_le_commutingAut (Fr : G →* G)
    (hp : ∀ σ : MulAut G, S.IsStandardFrobenius σ.toMonoidHom → σ ∈ Fr.commutingAut)
    (hg : ∀ σ : MulAut G, S.IsGraphAutomorphism σ → σ ∈ Fr.commutingAut) :
    S.fieldGraphAut ≤ Fr.commutingAut :=
  (Subgroup.closure_le _).mpr fun σ h => h.elim (hp σ) (hg σ)

/-- Characterisation: `F_0 = F_p ∈ D`.
Catalogue: rt-con-full-automorphism-group-finite-group-lie-type. -/
theorem mem_fieldGraphCommutingAut_of_isStandardFrobenius (Fr : G →* G) (σ : MulAut G)
    (h : S.IsStandardFrobenius σ.toMonoidHom) : σ ∈ S.fieldGraphCommutingAut Fr :=
  Subgroup.subset_closure (Or.inl h)

/-- Characterisation: every graph automorphism commuting with `F` lies in `D`.
Catalogue: rt-con-full-automorphism-group-finite-group-lie-type. -/
theorem mem_fieldGraphCommutingAut_of_isGraphAutomorphism (Fr : G →* G) {σ : MulAut G}
    (h : S.IsGraphAutomorphism σ) (hc : σ ∈ Fr.commutingAut) : σ ∈ S.fieldGraphCommutingAut Fr :=
  Subgroup.subset_closure (Or.inr ⟨h, hc⟩)

/-- Characterisation: `D ≤ E(G)`.
Catalogue: rt-con-full-automorphism-group-finite-group-lie-type. -/
theorem fieldGraphCommutingAut_le (Fr : G →* G) : S.fieldGraphCommutingAut Fr ≤ S.fieldGraphAut :=
  Subgroup.closure_mono (Set.union_subset_union_right _ fun _ h => h.1)

/-- Characterisation: if `F_p` commutes with `F`, then `D ≤ C_{Aut(G)}(F)` (so `D` acts on the
`F`-stable subgroups).
Catalogue: rt-con-full-automorphism-group-finite-group-lie-type. -/
theorem fieldGraphCommutingAut_le_commutingAut (Fr : G →* G)
    (hp : ∀ σ : MulAut G, S.IsStandardFrobenius σ.toMonoidHom → σ ∈ Fr.commutingAut) :
    S.fieldGraphCommutingAut Fr ≤ Fr.commutingAut :=
  (Subgroup.closure_le _).mpr fun σ h => h.elim (hp σ) And.right

/-- Characterisation: every element of `E(G^F)` is the restriction of an element of `E(G)`.
Catalogue: rt-def-group-e-induced-automorphisms. -/
theorem exists_of_mem_fieldGraphAutFixed (Fr : G →* G) (τ : MulAut (Fr.eqLocus (MonoidHom.id G)))
    (hτ : τ ∈ S.fieldGraphAutFixed Fr) : ∃ σ ∈ S.fieldGraphAut, ∀ g, (τ g : G) = σ g := by
  obtain ⟨σ, hσ, rfl⟩ := hτ
  exact ⟨σ.1, hσ, fun _ => rfl⟩

/-- Characterisation: `F` itself restricts to the identity of `G^F` (kernel contains `⟨F⟩`).
Catalogue: rt-def-group-e-induced-automorphisms. -/
theorem restrictFixed_eq_one (Fr : G →* G) (σ : Fr.commutingAut) (h : ∀ g, σ.1 g = Fr g) :
    Fr.restrictFixed σ = 1 :=
  MulEquiv.ext fun g => Subtype.ext ((h g).trans g.2)

/-- Characterisation: the restriction to `G♭` of `σ ∈ E(G) ∩ C_{Aut(G)}(F)` lies in `E(G♭)`.
Catalogue: rt-not-overgroup-g-diagonal-automorphisms. -/
theorem restrictDiagonalOvergroup_mem_fieldGraphAutOvergroup (Fr : G →* G)
    (σ : Fr.commutingAut) (hσ : (σ : MulAut G) ∈ S.fieldGraphAut) :
    Fr.restrictDiagonalOvergroup σ ∈ S.fieldGraphAutOvergroup Fr :=
  ⟨σ, hσ, rfl⟩

/-- Characterisation: every `τ ∈ E(G♭)` agrees on `G^F ≤ G♭` with some `τ' ∈ E(G^F)`.
Catalogue: rt-not-overgroup-g-diagonal-automorphisms. -/
theorem exists_fieldGraphAutFixed_of_mem_fieldGraphAutOvergroup (Fr : G →* G)
    (τ : MulAut Fr.diagonalOvergroup) (hτ : τ ∈ S.fieldGraphAutOvergroup Fr) :
    ∃ τ' ∈ S.fieldGraphAutFixed Fr, ∀ (g : G) (hg : g ∈ Fr.eqLocus (MonoidHom.id G))
      (hg' : g ∈ Fr.diagonalOvergroup), (τ' ⟨g, hg⟩ : G) = (τ ⟨g, hg'⟩ : G) := by
  obtain ⟨σ, hσ, rfl⟩ := hτ
  exact ⟨Fr.restrictFixed σ, ⟨σ, hσ, rfl⟩, fun _ _ _ => rfl⟩

end FieldGraph

section TypeD

variable {F : Type*} [Field F] {l : ℕ} {G : Type*} [Group G]

/-- Agreement: `γ_1` is the `γ̄ = (·)^{n°_1}` of the twisted Frobenius `F_q γ̄`.
Catalogue: rt-con-graph-type-automorphisms-1-2-g-g. -/
theorem graphTypeAut_zero (S : System F (rootsB l) (simpleRootB l) G)
    (ϖ : {ϖ : Fˣ // (ϖ : F) ^ 2 = -1}) :
    S.graphTypeAut ϖ 0 = MulAut.conj (S.graphWeylElt ϖ)⁻¹ := by
  simp [System.graphTypeAut, System.graphWeylElt]

/-- Degenerate: in rank `l = 1`, `e_l = e_1`, so `γ_2 = γ_1`.
Catalogue: rt-con-graph-type-automorphisms-1-2-g-g. -/
theorem graphTypeAut_one_eq_zero (S : System F (rootsB 1) (simpleRootB 1) G)
    (ϖ : {ϖ : Fˣ // (ϖ : F) ^ 2 = -1}) : S.graphTypeAut ϖ 1 = S.graphTypeAut ϖ 0 := by
  simp [System.graphTypeAut]

/-- `n_α(t)⁻¹ = n_α(-t)`. -/
theorem weylElt_inv (x : (Fin l → ℤ) → Multiplicative F →* G) (α : Fin l → ℤ) (t : Fˣ) :
    (weylElt x α t)⁻¹ = weylElt x α (-t) := by
  simp only [weylElt, mul_inv_rev, ← map_inv, ← ofAdd_neg, Units.val_neg, inv_neg, neg_neg,
    mul_assoc]

/-- Characterisation: `γ_i(x_e(u)) = x_{-e}(u)` for `e = e_1` (`i = 0`) and `e = e_l` (`i = 1`);
false for `n°_2 := n_{e_1}` when `l ≥ 2`.
Catalogue: rt-con-graph-type-automorphisms-1-2-g-g. -/
theorem graphTypeAut_apply_x (S : System F (rootsB l) (simpleRootB l) G)
    (ϖ : {ϖ : Fˣ // (ϖ : F) ^ 2 = -1}) (i : Fin 2) (hl : 1 ≤ l) (u : F) :
    S.graphTypeAut ϖ i (S.x (unitVec l (if i = 0 then 0 else l - 1)) (ofAdd u)) =
      S.x (-unitVec l (if i = 0 then 0 else l - 1)) (ofAdd u) := by
  set e := unitVec l (if i = 0 then 0 else l - 1)
  have he : e ∈ rootsB l := Or.inr ⟨if i = 0 then 0 else l - 1, by split_ifs <;> omega, Or.inl rfl⟩
  have key := S.weyl_conj e he (-ϖ.1) u
  have hϖ : -((((-ϖ.1)⁻¹ : Fˣ) : F)) ^ 2 * u = u := by
    have h0 : ((ϖ.1 : F)) ≠ 0 := ϖ.1.ne_zero
    rw [Units.val_inv_eq_inv_val, Units.val_neg, inv_neg, neg_sq, inv_pow, ϖ.2]
    simp
  rw [hϖ, ← weylElt_inv, inv_inv] at key
  simp only [System.graphTypeAut, MulAut.conj_apply, inv_inv]
  exact key

/-- Characterisation: `α'_i = s_{e_1}(α_i)`, the first coordinate negated (`γ = (·)^{n_{e_1}}`).
Catalogue: rt-def-graph-automorphism-type-d. -/
theorem swappedSimpleRootD_eq (i : Fin l) : swappedSimpleRootD l i =
    fun j : Fin l => if (j : ℕ) = 0 then -simpleRootD l i j else simpleRootD l i j := by
  funext j
  unfold swappedSimpleRootD simpleRootD
  split_ifs <;> simp only [unitVec, Pi.add_apply, Pi.sub_apply] <;> split_ifs <;> omega

/-- Characterisation: `γ` fixes `x_{±α_i}(t)` for `i ≥ 3` (index `≥ 2`).
Catalogue: rt-def-graph-automorphism-type-d. -/
theorem IsTypeDGraphAut.apply_eq_self {S : System F (rootsB l) (simpleRootB l) G}
    {γ : MulAut S.typeDSubgroup} (hγ : S.IsTypeDGraphAut γ) (g : S.typeDSubgroup) (i : Fin l)
    (hi : 2 ≤ (i : ℕ)) (ε : ℤˣ) (t : F) (hg : (g : G) = S.x ((ε : ℤ) • simpleRootD l i) (ofAdd t)) :
    γ g = g := by
  refine Subtype.ext ?_
  rw [hγ g i ε t hg, hg, swappedSimpleRootD, if_neg (by omega), if_neg (by omega)]

/-- For `2 ≤ l`, `α'_i = α_{s(i)}` with `s` the transposition of the indices `0, 1`. -/
theorem swappedSimpleRootD_eq_simpleRootD (hl : 2 ≤ l) (i : Fin l) :
    swappedSimpleRootD l i = simpleRootD l (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ i) := by
  rw [Equiv.swap_apply_def]
  unfold swappedSimpleRootD simpleRootD
  split_ifs <;> simp_all [Fin.ext_iff]

/-- For `2 ≤ l`, `±α_i ∈ Φ`. -/
theorem smul_simpleRootD_mem_rootsD (hl : 2 ≤ l) (ε : ℤˣ) (i : Fin l) :
    (ε : ℤ) • simpleRootD l i ∈ rootsD l := by
  have hε : (ε : ℤ) = 1 ∨ (ε : ℤ) = -1 := Int.units_eq_one_or ε |>.imp
    (fun h => by rw [h]; rfl) (fun h => by rw [h]; rfl)
  unfold simpleRootD
  split_ifs with h
  · exact ⟨0, 1, by omega, by omega, by omega, ε, ε, hε, hε, by rw [smul_add]⟩
  · refine ⟨i, i - 1, i.2, by omega, by omega, ε, -ε, hε, hε.symm.imp ?_ ?_, ?_⟩
    · intro h; omega
    · intro h; omega
    · rw [smul_sub, neg_smul, sub_eq_add_neg]

/-- Characterisation: for `2 ≤ l`, `γ⁻¹` is again the graph automorphism (`α'' = α`, `γ² = 1` on
the generators `x_{±α_i}(t)`).
Catalogue: rt-def-graph-automorphism-type-d. -/
theorem IsTypeDGraphAut.inv {S : System F (rootsB l) (simpleRootB l) G}
    {γ : MulAut S.typeDSubgroup} (hl : 2 ≤ l) (hγ : S.IsTypeDGraphAut γ) :
    S.IsTypeDGraphAut γ⁻¹ := by
  intro g i ε t hg
  set j := Equiv.swap (⟨0, by omega⟩ : Fin l) ⟨1, by omega⟩ i
  have hij : Equiv.swap (⟨0, by omega⟩ : Fin l) ⟨1, by omega⟩ j = i := Equiv.swap_apply_self _ _ _
  have hmem : S.x ((ε : ℤ) • simpleRootD l j) (ofAdd t) ∈ S.typeDSubgroup :=
    Subgroup.subset_closure (Set.mem_biUnion (smul_simpleRootD_mem_rootsD hl ε j) ⟨_, rfl⟩)
  have h := hγ ⟨_, hmem⟩ j ε t rfl
  rw [swappedSimpleRootD_eq_simpleRootD hl, hij, ← hg] at h
  have hinv : γ⁻¹ g = ⟨_, hmem⟩ := (MulEquiv.symm_apply_eq γ).mpr (Subtype.ext h.symm)
  rw [hinv, swappedSimpleRootD_eq_simpleRootD hl]

/-- Degenerate: in rank `l = 0` there are no simple roots, so every `γ` is the graph automorphism;
false for the empty predicate (a rank-`0` system exists, on `Unit`).
Catalogue: rt-def-graph-automorphism-type-d. -/
theorem isTypeDGraphAut_of_rank_zero (S : System F (rootsB 0) (simpleRootB 0) G)
    (γ : MulAut S.typeDSubgroup) : S.IsTypeDGraphAut γ :=
  fun _ i => i.elim0

end TypeD

/-- `F̂ = F̂_0^m γ̂` acts on `X` as `F = F_0^m γ`.
Catalogue: rt-not-automorphism-group-e-elements-e-f-0-f. -/
theorem fieldGraphAction_fieldGraphFrobenius {X : Type*} [Group X] (F₀ : MulAut X)
    (E₁ : Subgroup (MulAut X)) (hc : ∀ γ ∈ E₁, Commute F₀ γ) (m : ℕ) (γ : E₁) :
    MulAut.fieldGraphAction F₀ E₁ hc (MulAut.fieldGraphFrobenius F₀ E₁ m γ) = F₀ ^ m * γ := by
  simp [MulAut.fieldGraphAction, MulAut.fieldGraphFrobenius]

/-- Characterisation: `γ̂ = (1, γ)` acts on `X` as the graph automorphism `γ` itself.
Catalogue: rt-not-automorphism-group-e-elements-e-f-0-f. -/
theorem fieldGraphAction_graph {X : Type*} [Group X] (F₀ : MulAut X) (E₁ : Subgroup (MulAut X))
    (hc : ∀ γ ∈ E₁, Commute F₀ γ) (γ : E₁) : MulAut.fieldGraphAction F₀ E₁ hc (1, γ) = γ := by
  simp [MulAut.fieldGraphAction]

end AutomorphismSanity
