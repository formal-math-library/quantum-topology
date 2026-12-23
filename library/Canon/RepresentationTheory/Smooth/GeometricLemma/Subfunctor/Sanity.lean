import Canon.RepresentationTheory.Smooth.GeometricLemma.Subfunctor

open Representation
open scoped Pointwise

noncomputable section

namespace SubfunctorSanity

section AbstractGroup

variable {G : Type*} [Group G]

/-- A subgroup `H` with `H = MU` as sets is decomposable with respect to `(M, U)`. -/
theorem isDecomposable_of_coe_eq_mul (H M U : Subgroup G) (hH : (H : Set G) = (M : Set G) * U) :
    H.IsDecomposable M U := by
  have hM : M ≤ H := fun m hm => by
    rw [← SetLike.mem_coe, hH]; exact ⟨m, hm, 1, U.one_mem, mul_one m⟩
  have hU : U ≤ H := fun u hu => by
    rw [← SetLike.mem_coe, hH]; exact ⟨1, M.one_mem, u, hu, one_mul u⟩
  rw [Subgroup.IsDecomposable, inf_eq_right.2 hM, inf_eq_right.2 hU, ← hH, Set.inter_self]

/-- Degenerate pair `M = U = {e}`: every subgroup is decomposable (`H ∩ {e} = {e}`). -/
theorem isDecomposable_bot_bot (H : Subgroup G) : H.IsDecomposable ⊥ ⊥ := by
  rw [Subgroup.IsDecomposable, inf_bot_eq, Subgroup.coe_bot, Set.singleton_mul_singleton, mul_one]
  exact Set.inter_eq_right.2 (Set.singleton_subset_iff.2 H.one_mem)

/-- Non-instance: if `H` meets `M` and `U` trivially but contains some `g ≠ e` of `MU`, then `H` is
not decomposable with respect to `(M, U)` (e.g. the diagonal of `C₂ × C₂`). -/
theorem not_isDecomposable_of_mem (H M U : Subgroup G) (hM : H ⊓ M = ⊥) (hU : H ⊓ U = ⊥)
    {g : G} (hg : g ∈ H) (hgMU : g ∈ (M : Set G) * U) (hg1 : g ≠ 1) :
    ¬ H.IsDecomposable M U := by
  intro h
  have hg' : g ∈ (H : Set G) ∩ ((M : Set G) * U) := ⟨hg, hgMU⟩
  rw [h, hM, hU, Subgroup.coe_bot, Set.singleton_mul_singleton, mul_one,
    Set.mem_singleton_iff] at hg'
  exact hg1 hg'

variable {L : Type*} [AddCommGroup L] [Module ℂ L]

/-- `r_{V'',ψ''}`: in the coinvariants, `ρ(v) ℓ ≡ ψ(wvw⁻¹) ℓ` for `v ∈ V'' = M ∩ w⁻¹Vw`. -/
theorem orbitLocalisationRep_mk (M V : Subgroup G) (ψ : V →* ℂˣ) (w : G)
    (ρ : Representation ℂ M L) (v : ↥(M ⊓ V.comap (MulAut.conj w : G →* G))) (ℓ : L) :
    Coinvariants.mk (M.orbitLocalisationRep V ψ w ρ) (ρ ⟨v, (Subgroup.mem_inf.1 v.2).1⟩ ℓ) =
      (ψ ⟨MulAut.conj w (v : G), (Subgroup.mem_inf.1 v.2).2⟩ : ℂ) •
        Coinvariants.mk (M.orbitLocalisationRep V ψ w ρ) ℓ := by
  have h : Coinvariants.mk (M.orbitLocalisationRep V ψ w ρ)
      ((((ψ ⟨MulAut.conj w (v : G), (Subgroup.mem_inf.1 v.2).2⟩)⁻¹ : ℂˣ) : ℂ) •
        ρ ⟨v, (Subgroup.mem_inf.1 v.2).1⟩ ℓ) =
      Coinvariants.mk (M.orbitLocalisationRep V ψ w ρ) ℓ :=
    Coinvariants.mk_self_apply _ v ℓ
  rw [← h, map_smul, smul_smul, Units.mul_inv, one_smul]

/-- `ψ = 1`: the action of `V''` whose coinvariants are `r_{V'',1}(L)` is the restriction of `ρ`. -/
theorem orbitLocalisationRep_one (M V : Subgroup G) (w : G) (ρ : Representation ℂ M L)
    (v : ↥(M ⊓ V.comap (MulAut.conj w : G →* G))) (ℓ : L) :
    M.orbitLocalisationRep V 1 w ρ v ℓ = ρ ⟨v, (Subgroup.mem_inf.1 v.2).1⟩ ℓ := by
  simp only [Subgroup.orbitLocalisationRep, Representation.twist, MonoidHom.coe_mk, OneHom.coe_mk,
    MonoidHom.one_comp, MonoidHom.inv_apply, MonoidHom.one_apply, inv_one, Units.val_one,
    one_smul]
  rfl

end AbstractGroup

section OrbitFunctor

variable {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [AddCommGroup L] [Module ℂ L]

/-- `Φ_Z = 0` when condition `(θ)` fails. -/
theorem orbitFunctorSpace_eq_bot (M U N V : Subgroup G) (θ : U →* ℂˣ) (ψ : V →* ℂˣ) (w : G)
    (ε : ↥(M ⊓ N.comap (MulAut.conj w : G →* G)) →* ℂˣ) (ρ : Representation ℂ M L)
    (h : ¬ ∀ u : ↥(U ⊓ V.comap (MulAut.conj w : G →* G)),
      θ ⟨u, (Subgroup.mem_inf.1 u.2).1⟩ = ψ ⟨MulAut.conj w (u : G), (Subgroup.mem_inf.1 u.2).2⟩) :
    Subgroup.orbitFunctorSpace M U N V θ ψ w ε ρ = ⊥ := by
  rw [Subgroup.orbitFunctorSpace, if_neg h]

/-- `G` discrete, `M = V = {e}`, `U = N = G`, `w = 1`, `ε = 1`, `θ = χ`: `Φ_Z` is the
space of `i_{G,χ}` on `N = G`, which contains `n ↦ χ(n) ℓ`. -/
theorem character_mem_orbitFunctorSpace [DiscreteTopology G] (χ : G →* ℂˣ)
    (ψ : (⊥ : Subgroup G) →* ℂˣ) (ρ : Representation ℂ (⊥ : Subgroup G) L) (ℓ : L) :
    (fun n : (⊤ : Subgroup G) => (χ n : ℂ) •
      Coinvariants.mk ((⊥ : Subgroup G).orbitLocalisationRep ⊥ ψ 1 ρ) ℓ) ∈
      Subgroup.orbitFunctorSpace ⊥ ⊤ ⊤ ⊥ (χ.comp (⊤ : Subgroup G).subtype) ψ 1 1 ρ := by
  have hψ : ∀ x : (⊥ : Subgroup G), ψ x = 1 := fun x => by
    rw [show x = 1 from Subtype.ext (Subgroup.mem_bot.1 x.2), map_one]
  have hρ : ∀ x : (⊥ : Subgroup G), ρ x = 1 := fun x => by
    rw [show x = 1 from Subtype.ext (Subgroup.mem_bot.1 x.2), map_one]
  rw [Subgroup.orbitFunctorSpace, if_pos fun u => by
    have hu : (u : G) = 1 := by simpa using (Subgroup.mem_inf.1 u.2).2
    rw [hψ]
    exact (congrArg χ hu).trans (map_one χ)]
  refine ⟨fun u m n => ⟨(χ n : ℂ) • ℓ, by rw [map_smul], ?_⟩,
    ⟨⊥, isOpen_discrete _, fun n k hk => ?_⟩, {1}, isCompact_singleton,
    fun x _ => ⟨x, ⟨_, Subgroup.mem_top _, 1, Subgroup.one_mem _, mul_one _⟩, 1,
      Set.mem_singleton 1, mul_one x⟩⟩
  · have hm : (m : G) = 1 := Subgroup.mem_bot.1 (Subgroup.mem_inf.1 m.2).1
    simp only [hρ, hm, Subgroup.coe_mul, map_mul, map_one, MulAut.one_apply,
      MonoidHom.comp_apply, Subgroup.coe_subtype, MonoidHom.one_apply, mul_one,
      Module.End.one_apply, map_smul, smul_smul, Units.val_mul]
  · rw [Subgroup.mem_bot.1 hk, mul_one]

/-- `G` discrete, `M = N = G`, `U = V = {e}`, `w = 1`, `θ = 1`, so `M'' = G`: `Φ_Z` contains
`n ↦ ε(n) [ρ(n) ℓ]`, which tests the factors `ε(m)` and `ρ''(m)` of the defining condition. -/
theorem twisted_mem_orbitFunctorSpace [DiscreteTopology G]
    (ψ : (⊥ : Subgroup G) →* ℂˣ) (ρ : Representation ℂ (⊤ : Subgroup G) L)
    (ε : ↥((⊤ : Subgroup G) ⊓ (⊤ : Subgroup G).comap (MulAut.conj (1 : G) : G →* G)) →* ℂˣ)
    (ℓ : L) :
    (fun n : (⊤ : Subgroup G) => (ε ⟨n, by simp⟩ : ℂ) •
      Coinvariants.mk ((⊤ : Subgroup G).orbitLocalisationRep ⊥ ψ 1 ρ) (ρ n ℓ)) ∈
      Subgroup.orbitFunctorSpace ⊤ ⊥ ⊤ ⊥ 1 ψ 1 ε ρ := by
  have hψ : ∀ x : (⊥ : Subgroup G), ψ x = 1 := fun x => by
    rw [show x = 1 from Subtype.ext (Subgroup.mem_bot.1 x.2), map_one]
  rw [Subgroup.orbitFunctorSpace, if_pos fun u => by rw [hψ, MonoidHom.one_apply]]
  refine ⟨fun u m n => ⟨(ε ⟨n, by simp⟩ : ℂ) • ρ n ℓ, by rw [map_smul], ?_⟩,
    ⟨⊥, isOpen_discrete _, fun n k hk => ?_⟩, {1}, isCompact_singleton,
    fun x _ => ⟨x, ⟨1, Subgroup.one_mem _, _, by simp, one_mul _⟩, 1,
      Set.mem_singleton 1, mul_one x⟩⟩
  · have hu : (u : G) = 1 := Subgroup.mem_bot.1 (Subgroup.mem_inf.1 u.2).1
    have e : (⟨MulAut.conj 1 (u : G), (Subgroup.mem_inf.1 u.2).2⟩ *
        ⟨MulAut.conj 1 (m : G), (Subgroup.mem_inf.1 m.2).2⟩ * n : (⊤ : Subgroup G)) =
        ⟨m, (Subgroup.mem_inf.1 m.2).1⟩ * n := by
      ext; simp only [map_one, MulAut.one_apply, hu, one_mul, Subgroup.coe_mul]
    have eε : (⟨((⟨m, (Subgroup.mem_inf.1 m.2).1⟩ * n : (⊤ : Subgroup G)) : G), by simp⟩ :
        ↥((⊤ : Subgroup G) ⊓ (⊤ : Subgroup G).comap (MulAut.conj (1 : G) : G →* G))) =
        m * ⟨n, by simp⟩ := rfl
    simp only [e, eε, map_mul, Units.val_mul, MonoidHom.one_apply, one_mul,
      Module.End.mul_apply, map_smul, smul_smul]
  · rw [Subgroup.mem_bot.1 hk, mul_one]

end OrbitFunctor

section OrbitFunctorSmooth

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {L : Type*} [AddCommGroup L] [Module ℂ L]

/-- `Φ_Z(ρ)` is smooth: every vector is fixed by some open subgroup of `N` under right
translation. -/
theorem orbitFunctorRep_smooth (M U N V : Subgroup G) (θ : U →* ℂˣ) (ψ : V →* ℂˣ) (w : G)
    (ε : ↥(M ⊓ N.comap (MulAut.conj w : G →* G)) →* ℂˣ) (ρ : Representation ℂ M L)
    (f : M.orbitFunctorSpace U N V θ ψ w ε ρ) :
    ∃ K : Subgroup N, IsOpen (K : Set N) ∧ ∀ k ∈ K, M.orbitFunctorRep U N V θ ψ w ε ρ k f = f := by
  have hf := f.2
  unfold Subgroup.orbitFunctorSpace at hf
  split_ifs at hf with hθ
  · obtain ⟨-, ⟨K, hK, hfK⟩, -⟩ := hf
    exact ⟨K, hK, fun k hk => Subtype.ext (funext fun n => hfK n k hk)⟩
  · refine ⟨⊤, isOpen_univ, fun k _ => ?_⟩
    have h0 : f = 0 := Subtype.ext ((Submodule.mem_bot ℂ).1 hf)
    rw [h0, map_zero]

end OrbitFunctorSmooth

section Subfunctor

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {L : Type*} [AddCommGroup L] [Module ℂ L]
  (P : Subgroup G) (σ : Representation ℂ P L) (V : Subgroup G) (ψ : V →* ℂˣ)

/-- `r_{V,ψ}`: in `F(σ)`, `T(v) f ≡ ψ(v) f` (BZ's `E(V,ψ)` is spanned by `π(v)ξ - ψ(v)ξ`). -/
theorem inducedLocalisationRep_mk (f : P.inducedSpace σ) (v : V) :
    Coinvariants.mk (P.inducedLocalisationRep σ V ψ) (P.compactInducedRep σ v f) =
      (ψ v : ℂ) • Coinvariants.mk (P.inducedLocalisationRep σ V ψ) f := by
  have h : Coinvariants.mk (P.inducedLocalisationRep σ V ψ)
      ((((ψ v)⁻¹ : ℂˣ) : ℂ) • P.compactInducedRep σ v f) =
      Coinvariants.mk (P.inducedLocalisationRep σ V ψ) f :=
    Coinvariants.mk_self_apply _ v f
  rw [← h, map_smul, smul_smul, Units.mul_inv, one_smul]

/-- `ψ = 1`: the action of `V` whose coinvariants are `r_{V,1}(T)` is the restriction of `T`. -/
theorem inducedLocalisationRep_one (v : V) (f : P.inducedSpace σ) :
    P.inducedLocalisationRep σ V 1 v f = P.compactInducedRep σ v f := by
  simp only [Subgroup.inducedLocalisationRep, Representation.twist, MonoidHom.coe_mk,
    OneHom.coe_mk, MonoidHom.inv_apply, MonoidHom.one_apply, inv_one, Units.val_one, one_smul,
    MonoidHom.comp_apply, Subgroup.coe_subtype]

/-- `F_∅ = 0`. -/
theorem jacquetInducedSubspace_empty : P.jacquetInducedSubspace σ V ψ ∅ = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨f, hf, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_iInf, Set.mem_ofPred_eq,
    LinearMap.mem_ker, LinearMap.proj_apply, Submodule.subtype_apply, Set.mem_empty_iff_false,
    not_false_eq_true, forall_const] at hf
  have hf0 : f = 0 := Subtype.ext (funext hf)
  rw [hf0, map_zero]
  exact zero_mem _

/-- `F_X` is the image of all of `i(L)` in `F(σ) = r_{V,ψ}(T)`. -/
theorem jacquetInducedSubspace_univ_eq_map_top :
    P.jacquetInducedSubspace σ V ψ Set.univ = Submodule.map (Coinvariants.mk _) ⊤ := by
  rw [Subgroup.jacquetInducedSubspace]
  congr 1
  rw [eq_top_iff]
  intro f _
  simp only [Submodule.mem_comap, Submodule.mem_iInf, Set.mem_ofPred_eq, Set.mem_univ,
    not_true_eq_false, false_implies, implies_true]

/-- `F_X = F`. -/
theorem jacquetInducedSubspace_univ : P.jacquetInducedSubspace σ V ψ Set.univ = ⊤ := by
  rw [jacquetInducedSubspace_univ_eq_map_top, Submodule.map_top, LinearMap.range_eq_top]
  exact Coinvariants.mk_surjective _

/-- `Y ⊆ Y'` implies `F_Y ≤ F_{Y'}`. -/
theorem jacquetInducedSubspace_mono {Y Y' : Set (Quotient (QuotientGroup.rightRel P))}
    (h : Y ⊆ Y') : P.jacquetInducedSubspace σ V ψ Y ≤ P.jacquetInducedSubspace σ V ψ Y' := by
  rintro _ ⟨f, hf, rfl⟩
  refine ⟨f, ?_, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_iInf, Set.mem_ofPred_eq,
    LinearMap.mem_ker, LinearMap.proj_apply, Submodule.subtype_apply] at hf ⊢
  exact fun g hg => hf g fun hY => hg (h hY)

/-- `F_∅ = 0`: the subquotient for `Z = ∅` is trivial. -/
theorem jacquetInducedSubquotient_empty :
    Subsingleton (P.jacquetInducedSubquotient σ V ψ ∅) := by
  unfold Subgroup.jacquetInducedSubquotient
  rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top]
  exact jacquetInducedSubspace_mono P σ V ψ (Set.union_empty _).subset

/-- `F_X ≅ F`: for `Z = X`, `Y = ∅` and `F_Z = F_X / 0 ≅ F(σ)`. -/
theorem jacquetInducedSubquotient_univ :
    Nonempty (P.jacquetInducedSubquotient σ V ψ Set.univ ≃ₗ[ℂ]
      Coinvariants (P.inducedLocalisationRep σ V ψ)) := by
  unfold Subgroup.jacquetInducedSubquotient
  have hY : P.jacquetInducedSubspace σ V ψ (closure Set.univ)ᶜ = ⊥ := by
    rw [closure_univ, Set.compl_univ]; exact jacquetInducedSubspace_empty P σ V ψ
  have hA : P.jacquetInducedSubspace σ V ψ ((closure Set.univ)ᶜ ∪ Set.univ) = ⊤ := by
    rw [Set.union_univ]; exact jacquetInducedSubspace_univ P σ V ψ
  exact ⟨(Submodule.quotEquivOfEqBot _
    (by rw [hY, Submodule.comap_bot, Submodule.ker_subtype])).trans (LinearEquiv.ofTop _ hA)⟩

variable (N : Subgroup G) (hN : ∀ (n : N) (v : V), (n : G) * v * (n : G)⁻¹ ∈ V)
  (hψ : ∀ (n : N) (v : V), ψ ⟨_, hN n v⟩ = ψ v) (χ : N →* ℂˣ)

/-- The `N`-action on `F(σ)` sends the class of `f` to `χ(n)` times the class of `T(n) f`
(`χ` the normalising character, BZ's `mod_V^{-1/2}`). -/
theorem jacquetInducedRep_mk (n : N) (f : P.inducedSpace σ) :
    P.jacquetInducedRep σ V N ψ hN hψ χ n (Coinvariants.mk _ f) =
      (χ n : ℂ) • Coinvariants.mk (P.inducedLocalisationRep σ V ψ) (P.compactInducedRep σ n f) :=
  rfl

/-- `F_Y` is stable under the `N`-action when `Y` is stable under right translation by `N`. -/
theorem jacquetInducedSubspace_le_comap (Y : Set (Quotient (QuotientGroup.rightRel P)))
    (hY : ∀ (g : G) (n : N), Quotient.mk _ g ∈ Y → Quotient.mk _ (g * n) ∈ Y) (n : N) :
    P.jacquetInducedSubspace σ V ψ Y ≤
      (P.jacquetInducedSubspace σ V ψ Y).comap (P.jacquetInducedRep σ V N ψ hN hψ χ n) := by
  rintro _ ⟨f, hf, rfl⟩
  rw [Submodule.mem_comap, jacquetInducedRep_mk]
  refine Submodule.smul_mem _ _ ⟨P.compactInducedRep σ n f, ?_, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_iInf, Set.mem_ofPred_eq,
    LinearMap.mem_ker, LinearMap.proj_apply, Submodule.subtype_apply] at hf ⊢
  have hY' (g : G) : Quotient.mk _ (g * n) ∈ Y → Quotient.mk _ g ∈ Y := fun h => by
    simpa only [Subgroup.coe_inv, mul_inv_cancel_right] using hY _ n⁻¹ h
  exact fun g hg => hf (g * n) fun h => hg (hY' g h)

/-- The `N`-action on `F_Z(σ)` sends the class of an element `x` of the subspace cut out by
`(closure Z)ᶜ ∪ Z` to the class of its image under the `N`-action on `F(σ)`. -/
theorem jacquetInducedSubquotientRep_mk (Z : Set (Quotient (QuotientGroup.rightRel P)))
    (hZ : ∀ (g : G) (n : N), Quotient.mk _ g ∈ Z → Quotient.mk _ (g * n) ∈ Z) (n : N)
    (x : P.jacquetInducedSubspace σ V ψ ((closure Z)ᶜ ∪ Z))
    (hx : P.jacquetInducedRep σ V N ψ hN hψ χ n x ∈
      P.jacquetInducedSubspace σ V ψ ((closure Z)ᶜ ∪ Z)) :
    P.jacquetInducedSubquotientRep σ V N ψ hN hψ χ Z hZ n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨_, hx⟩ :=
  rfl

/-- `Z = X`, any `N`: the identification `F_X = F_X / F_∅ ≅ F(σ)` of
`jacquetInducedSubquotient_univ` intertwines the `N`-action on `F_X(σ)` with the `N`-action on
`F(σ)`, so the action on `F_Z` is the one induced from `F(σ)`. -/
theorem jacquetInducedSubquotientRep_univ :
    ∃ e : P.jacquetInducedSubquotient σ V ψ Set.univ ≃ₗ[ℂ]
        Coinvariants (P.inducedLocalisationRep σ V ψ),
      ∀ (n : N) x, e (P.jacquetInducedSubquotientRep σ V N ψ hN hψ χ Set.univ
          (fun _ _ _ => Set.mem_univ _) n x) = P.jacquetInducedRep σ V N ψ hN hψ χ n (e x) := by
  have hY : P.jacquetInducedSubspace σ V ψ (closure Set.univ)ᶜ = ⊥ := by
    rw [closure_univ, Set.compl_univ]; exact jacquetInducedSubspace_empty P σ V ψ
  have hA : P.jacquetInducedSubspace σ V ψ ((closure Set.univ)ᶜ ∪ Set.univ) = ⊤ := by
    rw [Set.union_univ]; exact jacquetInducedSubspace_univ P σ V ψ
  refine ⟨(Submodule.quotEquivOfEqBot _
    (by rw [hY, Submodule.comap_bot, Submodule.ker_subtype])).trans (LinearEquiv.ofTop _ hA),
    fun n x => ?_⟩
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

end Subfunctor

section SelfAction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {L : Type*} [AddCommGroup L] [Module ℂ L]
  (P : Subgroup G) (σ : Representation ℂ P L) (V : Subgroup G) (ψ : V →* ℂˣ)

/-- `N = V`: `v ∈ V` acts on `F(σ) = r_{V,ψ}(T)` as the scalar `χ(v)ψ(v)`, since `T(v) f ≡ ψ(v) f`
there; for `ψ = 1`, `χ = 1` the action on `r_{V,1}(T)` is the identity. -/
theorem jacquetInducedRep_self_apply (hN : ∀ (n : V) (v : V), (n : G) * v * (n : G)⁻¹ ∈ V)
    (hψ : ∀ (n : V) (v : V), ψ ⟨_, hN n v⟩ = ψ v) (χ : V →* ℂˣ) (v : V)
    (x : Coinvariants (P.inducedLocalisationRep σ V ψ)) :
    P.jacquetInducedRep σ V V ψ hN hψ χ v x = ((χ v * ψ v : ℂˣ) : ℂ) • x := by
  obtain ⟨f, rfl⟩ := Coinvariants.mk_surjective _ x
  rw [jacquetInducedRep_mk, inducedLocalisationRep_mk, smul_smul, Units.val_mul]

/-- `N = V`: `v ∈ V` acts on `F_Z(σ)` as the scalar `χ(v)ψ(v)`, the action induced from `F(σ)`
(`jacquetInducedRep_self_apply`); for `ψ = 1`, `χ = 1` it is the identity. -/
theorem jacquetInducedSubquotientRep_self_apply
    (hN : ∀ (n : V) (v : V), (n : G) * v * (n : G)⁻¹ ∈ V)
    (hψ : ∀ (n : V) (v : V), ψ ⟨_, hN n v⟩ = ψ v) (χ : V →* ℂˣ)
    (Z : Set (Quotient (QuotientGroup.rightRel P)))
    (hZ : ∀ (g : G) (n : V), Quotient.mk _ g ∈ Z → Quotient.mk _ (g * n) ∈ Z) (v : V)
    (x : P.jacquetInducedSubquotient σ V ψ Z) :
    P.jacquetInducedSubquotientRep σ V V ψ hN hψ χ Z hZ v x = ((χ v * ψ v : ℂˣ) : ℂ) • x := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hy : P.jacquetInducedRep σ V V ψ hN hψ χ v y ∈
      P.jacquetInducedSubspace σ V ψ ((closure Z)ᶜ ∪ Z) := by
    rw [jacquetInducedRep_self_apply]
    exact Submodule.smul_mem _ _ y.2
  rw [jacquetInducedSubquotientRep_mk P σ V ψ V hN hψ χ Z hZ v y hy,
    ← Submodule.Quotient.mk_smul]
  congr 1
  exact Subtype.ext (jacquetInducedRep_self_apply P σ V ψ hN hψ χ v y)

end SelfAction

section OrbitFunctorAction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G]
  {L : Type*} [AddCommGroup L] [Module ℂ L]

/-- In the example of `character_mem_orbitFunctorSpace`, right translation by `n₀`
multiplies `n ↦ χ(n) ℓ` by `χ(n₀)`. -/
theorem orbitFunctorRep_character (χ : G →* ℂˣ) (ψ : (⊥ : Subgroup G) →* ℂˣ)
    (ρ : Representation ℂ (⊥ : Subgroup G) L) (ℓ : L) (n₀ : (⊤ : Subgroup G)) :
    Subgroup.orbitFunctorRep ⊥ ⊤ ⊤ ⊥ (χ.comp (⊤ : Subgroup G).subtype) ψ 1 1 ρ n₀
        ⟨_, character_mem_orbitFunctorSpace χ ψ ρ ℓ⟩ =
      (χ n₀ : ℂ) • ⟨_, character_mem_orbitFunctorSpace χ ψ ρ ℓ⟩ := by
  refine Subtype.ext (funext fun n => ?_)
  change (χ (n * n₀ : (⊤ : Subgroup G)) : ℂ) •
      Coinvariants.mk ((⊥ : Subgroup G).orbitLocalisationRep ⊥ ψ 1 ρ) ℓ =
    (χ n₀ : ℂ) • (χ n : ℂ) • Coinvariants.mk ((⊥ : Subgroup G).orbitLocalisationRep ⊥ ψ 1 ρ) ℓ
  rw [Subgroup.coe_mul, map_mul, Units.val_mul, mul_smul, smul_comm]

end OrbitFunctorAction

section Modulus

open MeasureTheory MeasureTheory.Measure
open scoped NNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G]

/-- `mod_H ∘ φ` at `k` is the modulus `conjModulus H H (φ k)` of `Ad (φ k)` on `H`. -/
theorem conjModulusCharacter_apply (H : Subgroup G) [LocallyCompactSpace H] (μ : Measure H)
    [IsHaarMeasure μ] [μ.Regular] {K : Type*} [Group K] (φ : K →* G)
    (hφ : ∀ k, H.map (MulAut.conj (φ k) : G →* G) = H) (k : K) :
    ((H.conjModulusCharacter μ φ hφ k : ℝ≥0ˣ) : ℝ≥0) = H.conjModulus H (φ k) (hφ k) μ μ :=
  rfl

/-- `mod_H ∘ φ` at `k` is Mathlib's `mulEquivHaarChar` of `Ad (φ k) : h ↦ φ(k) h φ(k)⁻¹`,
a homeomorphic automorphism of `H` (not `1` unless `Ad (φ k)` preserves the Haar measure). -/
theorem conjModulusCharacter_eq_mulEquivHaarChar (H : Subgroup G) [LocallyCompactSpace H]
    (μ : Measure H) [IsHaarMeasure μ] [μ.Regular] {K : Type*} [Group K] (φ : K →* G)
    (hφ : ∀ k, H.map (MulAut.conj (φ k) : G →* G) = H) (k : K) :
    ((H.conjModulusCharacter μ φ hφ k : ℝ≥0ˣ) : ℝ≥0) = mulEquivHaarChar
      ({ toMulEquiv := (MulEquiv.subgroupMap (MulAut.conj (φ k)) H).trans
            (MulEquiv.subgroupCongr (hφ k))
         continuous_toFun := continuous_induced_rng.2 <|
           (continuous_const.mul continuous_subtype_val).mul continuous_const
         continuous_invFun := continuous_induced_rng.2 <|
           (continuous_const.mul continuous_subtype_val).mul continuous_const } : H ≃ₜ* H) := by
  change H.conjModulus H (φ k) (hφ k) μ μ = _
  rw [Subgroup.conjModulus]
  have hb (ϕ : H ≃ₜ* H) : haarScalarFactor (μ.map ϕ.symm) μ = mulEquivHaarChar ϕ := by
    have hc := mulEquivHaarChar_smul_map μ ϕ.symm
    have h0 := (mulEquivHaarChar_pos ϕ.symm).ne'
    have hm : μ.map ϕ.symm = (mulEquivHaarChar ϕ.symm)⁻¹ • μ := by
      conv_rhs => rw [← hc]
      rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
    have key (ν : Measure H) [IsFiniteMeasureOnCompacts ν] [IsMulLeftInvariant ν]
        (hν : ν = (mulEquivHaarChar ϕ.symm)⁻¹ • μ) :
        haarScalarFactor ν μ = (mulEquivHaarChar ϕ.symm)⁻¹ := by
      subst hν
      rw [haarScalarFactor_smul, haarScalarFactor_self, smul_eq_mul, mul_one]
    rw [key _ hm, mulEquivHaarChar_symm, inv_inv]
  exact hb _

/-- `mod_H ∘ φ = 1` when `H` is compact (Mathlib's `mulEquivHaarChar_eq_one_of_compactSpace`). -/
theorem conjModulusCharacter_eq_one_of_compactSpace (H : Subgroup G) [LocallyCompactSpace H]
    [CompactSpace H] (μ : Measure H) [IsHaarMeasure μ] [μ.Regular] {K : Type*} [Group K]
    (φ : K →* G) (hφ : ∀ k, H.map (MulAut.conj (φ k) : G →* G) = H) :
    H.conjModulusCharacter μ φ hφ = 1 := by
  refine MonoidHom.ext fun k => Units.ext ?_
  rw [conjModulusCharacter_apply, Subgroup.conjModulus, MonoidHom.one_apply, Units.val_one]
  have key (ν : Measure H) [IsFiniteMeasureOnCompacts ν] [IsMulLeftInvariant ν] (hν : ν = μ) :
      haarScalarFactor ν μ = 1 := by
    subst hν; exact haarScalarFactor_self ν
  have hc := mulEquivHaarChar_smul_map μ (ContinuousMulEquiv.symm
    { toMulEquiv := (MulEquiv.subgroupMap (MulAut.conj (φ k)) H).trans
        (MulEquiv.subgroupCongr (hφ k))
      continuous_toFun := continuous_induced_rng.2 <|
        (continuous_const.mul continuous_subtype_val).mul continuous_const
      continuous_invFun := continuous_induced_rng.2 <|
        (continuous_const.mul continuous_subtype_val).mul continuous_const })
  rw [mulEquivHaarChar_eq_one_of_compactSpace, one_smul] at hc
  exact key _ hc

variable (P Q M U N V : Subgroup G) (w : G)
  [LocallyCompactSpace U] [LocallyCompactSpace ↥(U ⊓ Q.comap (MulAut.conj w : G →* G))]
  [LocallyCompactSpace V] [LocallyCompactSpace ↥(V ⊓ P.comap (MulAut.conj w⁻¹ : G →* G))]
  [LocallyCompactSpace ↥(M ⊓ V.comap (MulAut.conj w : G →* G))]
  [LocallyCompactSpace ↥(N ⊓ U.comap (MulAut.conj w⁻¹ : G →* G))]
  (μU : Measure U) (μUQ : Measure ↥(U ⊓ Q.comap (MulAut.conj w : G →* G)))
  (μV : Measure V) (μVP : Measure ↥(V ⊓ P.comap (MulAut.conj w⁻¹ : G →* G)))
  (μV' : Measure ↥(M ⊓ V.comap (MulAut.conj w : G →* G)))
  (μU' : Measure ↥(N ⊓ U.comap (MulAut.conj w⁻¹ : G →* G)))
  [IsHaarMeasure μU] [μU.Regular] [IsHaarMeasure μUQ] [μUQ.Regular]
  [IsHaarMeasure μV] [μV.Regular] [IsHaarMeasure μVP] [μVP.Regular]
  [IsHaarMeasure μV'] [μV'.Regular] [IsHaarMeasure μU'] [μU'.Regular]
  (hU : ∀ m : ↥(M ⊓ N.comap (MulAut.conj w : G →* G)),
    U.map (MulAut.conj (m : G) : G →* G) = U)
  (hUQ : ∀ m : ↥(M ⊓ N.comap (MulAut.conj w : G →* G)),
    (U ⊓ Q.comap (MulAut.conj w : G →* G)).map (MulAut.conj (m : G) : G →* G) =
      U ⊓ Q.comap (MulAut.conj w : G →* G))
  (hV : ∀ m : ↥(M ⊓ N.comap (MulAut.conj w : G →* G)),
    V.map (MulAut.conj (MulAut.conj w (m : G)) : G →* G) = V)
  (hVP : ∀ m : ↥(M ⊓ N.comap (MulAut.conj w : G →* G)),
    (V ⊓ P.comap (MulAut.conj w⁻¹ : G →* G)).map
      (MulAut.conj (MulAut.conj w (m : G)) : G →* G) = V ⊓ P.comap (MulAut.conj w⁻¹ : G →* G))
  (hV' : ∀ m : ↥(M ⊓ N.comap (MulAut.conj w : G →* G)),
    (M ⊓ V.comap (MulAut.conj w : G →* G)).map (MulAut.conj (m : G) : G →* G) =
      M ⊓ V.comap (MulAut.conj w : G →* G))
  (hU' : ∀ m : ↥(M ⊓ N.comap (MulAut.conj w : G →* G)),
    (N ⊓ U.comap (MulAut.conj w⁻¹ : G →* G)).map
      (MulAut.conj (MulAut.conj w (m : G)) : G →* G) = N ⊓ U.comap (MulAut.conj w⁻¹ : G →* G))

/-- `ε(m)² = mod_U(m) mod_{U∩w⁻¹Q}(m)⁻¹ mod_V(n'') mod_{V∩wP}(n'')⁻¹ mod_{V''}(m)⁻¹
mod_{U''}(n'')` with `n'' = wmw⁻¹`: `δ₁(m)² · δ₂(n'')² · mod_{V''}(m)⁻¹ · mod_{U''}(n'')`. -/
theorem orbitModulusTwist_sq (m : ↥(M ⊓ N.comap (MulAut.conj w : G →* G))) :
    ((Subgroup.orbitModulusTwist P Q M U N V w μU μUQ μV μVP μV' μU' hU hUQ hV hVP hV' hU' m :
        ℂˣ) : ℂ) ^ 2 =
      (((U.conjModulus U (m : G) (hU m) μU μU *
        (Subgroup.conjModulus _ _ (m : G) (hUQ m) μUQ μUQ)⁻¹ *
        V.conjModulus V (MulAut.conj w (m : G)) (hV m) μV μV *
        (Subgroup.conjModulus _ _ (MulAut.conj w (m : G)) (hVP m) μVP μVP)⁻¹ *
        (Subgroup.conjModulus _ _ (m : G) (hV' m) μV' μV')⁻¹ *
        Subgroup.conjModulus _ _ (MulAut.conj w (m : G)) (hU' m) μU' μU' : ℝ≥0) : ℝ) : ℂ) := by
  rw [Subgroup.orbitModulusTwist, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0,
    ← Complex.ofReal_pow, ← NNReal.coe_pow, NNReal.sq_sqrt]
  rfl

/-- `ε = 1` when the six subgroups `U`, `U ∩ w⁻¹Qw`, `V`, `V ∩ wPw⁻¹`, `V''`, `U''` are compact:
every modulus factor is `1` (`conjModulusCharacter_eq_one_of_compactSpace`). -/
theorem orbitModulusTwist_eq_one_of_compactSpace [CompactSpace U]
    [CompactSpace ↥(U ⊓ Q.comap (MulAut.conj w : G →* G))] [CompactSpace V]
    [CompactSpace ↥(V ⊓ P.comap (MulAut.conj w⁻¹ : G →* G))]
    [CompactSpace ↥(M ⊓ V.comap (MulAut.conj w : G →* G))]
    [CompactSpace ↥(N ⊓ U.comap (MulAut.conj w⁻¹ : G →* G))] :
    Subgroup.orbitModulusTwist P Q M U N V w μU μUQ μV μVP μV' μU' hU hUQ hV hVP hV' hU' = 1 := by
  refine MonoidHom.ext fun m => Units.ext ?_
  let M'' := M ⊓ N.comap (MulAut.conj w : G →* G)
  let c : M'' →* G := (MulAut.conj w : G →* G).comp M''.subtype
  rw [Subgroup.orbitModulusTwist, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0,
    conjModulusCharacter_eq_one_of_compactSpace U μU M''.subtype hU,
    conjModulusCharacter_eq_one_of_compactSpace (U ⊓ Q.comap (MulAut.conj w : G →* G)) μUQ
      M''.subtype hUQ,
    conjModulusCharacter_eq_one_of_compactSpace V μV c hV,
    conjModulusCharacter_eq_one_of_compactSpace (V ⊓ P.comap (MulAut.conj w⁻¹ : G →* G)) μVP
      c hVP,
    conjModulusCharacter_eq_one_of_compactSpace (M ⊓ V.comap (MulAut.conj w : G →* G)) μV'
      M''.subtype hV',
    conjModulusCharacter_eq_one_of_compactSpace (N ⊓ U.comap (MulAut.conj w⁻¹ : G →* G)) μU'
      c hU']
  simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.one_apply, inv_one, mul_one,
    Units.val_one, NNReal.sqrt_one, NNReal.coe_one, Complex.ofReal_one]

end Modulus

end SubfunctorSanity

