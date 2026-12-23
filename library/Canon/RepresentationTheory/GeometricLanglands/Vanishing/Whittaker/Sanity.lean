import Canon.RepresentationTheory.GeometricLanglands.Vanishing.Whittaker
import Canon.AlgebraicGeometry.Stack.BunG.Uniformization

noncomputable section

universe w v u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Laumon AlgebraicGeometry.Drinfeld

namespace WhittakerSanity

section Nu

variable {X S : Scheme.{u}} {p : X ⟶ S} {T : Over S} {L : ℕ → (family p T).Modules} {n : ℕ}

/-- Agreement: `Q_{k+1} → Q_k` is the tower's forgetful map `π_{k+1,k}` (at `n = 2`, `ν = π_{2,1}`).
Catalogue: rt-con-sheaf-w-e-q-morphism-aut-e. -/
theorem restrict_succ_obj {k : ℕ} (q : PluckerData p T L n (k + 1)) :
    (PluckerData.restrict (Nat.le_succ k)).obj q = PluckerData.forget.obj q :=
  rfl

/-- Degenerate `n = 1`: `ν : Q_1 → Bun'_1` is the identity on points (`s_1` is kept as it is).
Catalogue: rt-con-sheaf-w-e-q-morphism-aut-e. -/
theorem restrict_refl_obj {k : ℕ} (q : PluckerData p T L n k) :
    (PluckerData.restrict (le_refl k)).obj q = q :=
  rfl

end Nu

section Sheaf

variable {C : Type u} [Category.{v} C] (F : ShriekSheafFormalism.{w} C)

/-- On a one-component `Q` (`ι_d = 𝟙`), `W_E ≅ W^d_E` for every `d`.
Catalogue: rt-con-sheaf-w-e-q-morphism-aut-e. -/
theorem whittakerSheaf_single (Q : C) (W : ℕ → F.D Q) (WE : WhittakerSheaf F (fun _ ↦ 𝟙 Q) W)
    (d : ℕ) : Nonempty (WE.obj ≅ W d) :=
  ⟨((F.pullId Q).app WE.obj).symm ≪≫ WE.restrictIso d⟩

/-- Non-vacuity: a constant family on a one-component `Q` is realised by its value.
Catalogue: rt-con-sheaf-w-e-q-morphism-aut-e. -/
theorem whittakerSheaf_const (Q : C) (K : F.D Q) :
    Nonempty (WhittakerSheaf F (fun _ ↦ 𝟙 Q) (fun _ ↦ K)) :=
  ⟨⟨K, fun _ ↦ (F.pullId Q).app K⟩⟩

/-- Degenerate `ν = 𝟙` (`n = 1`, `Q = Bun'_1`): `Aut'_E ≅ W_E`.
Catalogue: rt-con-sheaf-w-e-q-morphism-aut-e. -/
theorem autPrime_id {Q : C} {Qd : ℕ → C} {ι : ∀ d, Qd d ⟶ Q} {W : ∀ d, F.D (Qd d)}
    (WE : WhittakerSheaf F ι W) : Nonempty (autPrime (𝟙 Q) WE ≅ WE.obj) :=
  ⟨(F.pushShriekId Q).app WE.obj⟩

/-- `ν = 𝟙` on a one-component `Q`: `Aut'_E ≅ W^d_E`.
Catalogue: rt-con-sheaf-w-e-q-morphism-aut-e. -/
theorem autPrime_single (Q : C) (W : ℕ → F.D Q) (WE : WhittakerSheaf F (fun _ ↦ 𝟙 Q) W)
    (d : ℕ) : Nonempty (autPrime (𝟙 Q) WE ≅ W d) :=
  ⟨(F.pushShriekId Q).app WE.obj ≪≫ ((F.pullId Q).app WE.obj).symm ≪≫ WE.restrictIso d⟩

end Sheaf

section Fibre

variable {k O V Q : Type*} [CommRing k] [CommRing O] [Algebra k O]
  [AddCommGroup V] [Module O V] [Module k V] [IsScalarTower k O V]
  [AddCommGroup Q] [Module O Q]

/-- Degenerate `i = 0`: `E^0_k = Hom(M/M_k, M_k)/Hom(M/M_k, M_k) = 0`.
Catalogue: rt-con-tower-vector-bundles-e-i-k-q-k-y-dual-i-k. -/
theorem twistHomQuotient_zero_subsingleton (Λ : Submodule O V) (t : O) :
    Subsingleton (Submodule.TwistHomQuotient Q Λ t 0) := by
  rw [Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top]
  intro f
  refine ⟨(Submodule.inclusion fun v (hv : v ∈ Λ.twist t 0) ↦ ?_).comp f,
    LinearMap.ext fun _ ↦ rfl⟩
  change t ^ 0 • v ∈ Λ at hv
  simpa using hv

/-- Computation: `O = ℤ`, `t = 2`, `Λ = 2ℤ ⊂ V = ℤ`, `Q = ℤ`:
`E^1 = Hom(ℤ, ℤ)/Hom(ℤ, 2ℤ) ≠ 0` (the identity is not a map into `2ℤ`).
Catalogue: rt-con-tower-vector-bundles-e-i-k-q-k-y-dual-i-k. -/
theorem twistHomQuotient_one_nontrivial :
    Nontrivial (Submodule.TwistHomQuotient ℤ (Submodule.span ℤ {(2 : ℤ)}) (2 : ℤ) 1) := by
  rw [Submodule.Quotient.nontrivial_iff]
  intro htop
  have h1 : (1 : ℤ) ∈ (Submodule.span ℤ {(2 : ℤ)}).twist 2 1 := by
    show (2 : ℤ) ^ 1 • (1 : ℤ) ∈ Submodule.span ℤ {(2 : ℤ)}
    simp [Submodule.mem_span_singleton_self]
  obtain ⟨f, hf⟩ := LinearMap.range_eq_top.1 htop (LinearMap.toSpanSingleton ℤ _ ⟨1, h1⟩)
  have hv : ((f 1 : Submodule.span ℤ {(2 : ℤ)}) : ℤ) = 1 := by
    have := congrArg Subtype.val (LinearMap.congr_fun hf 1)
    simp at this
    exact this
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hv ▸ (f 1).2)
  simp only [smul_eq_mul] at ha
  omega

/-- `E^i_k → E^i_k` (the inclusion for `i ≤ i`) is the identity.
Catalogue: rt-con-tower-vector-bundles-e-i-k-q-k-y-dual-i-k. -/
theorem twistHomQuotient_map_refl (Λ : Submodule O V) (t : O) (i : ℕ) :
    Submodule.TwistHomQuotient.map (k := k) (Q := Q) Λ t (le_refl i) = LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using Submodule.Quotient.induction_on with
  | H f => rfl

/-- `pr_{i,i} : Ě^i_k → Ě^i_k` is the identity.
Catalogue: rt-con-tower-vector-bundles-e-i-k-q-k-y-dual-i-k. -/
theorem dualProj_refl (Λ : Submodule O V) (t : O) (i : ℕ) :
    Submodule.TwistHomQuotient.dualProj (k := k) (Q := Q) Λ t (le_refl i) = LinearMap.id := by
  refine LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_
  induction x using Submodule.Quotient.induction_on with
  | H f => rfl

/-- `pr_{i',i} ∘ pr_{i'',i'} = pr_{i'',i}` for `i ≤ i' ≤ i''`.
Catalogue: rt-con-tower-vector-bundles-e-i-k-q-k-y-dual-i-k. -/
theorem dualProj_comp (Λ : Submodule O V) (t : O) {i i' i'' : ℕ} (h : i ≤ i') (h' : i' ≤ i'') :
    (Submodule.TwistHomQuotient.dualProj (k := k) (Q := Q) Λ t h).comp
      (Submodule.TwistHomQuotient.dualProj Λ t h') =
      Submodule.TwistHomQuotient.dualProj Λ t (h.trans h') := by
  refine LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_
  induction x using Submodule.Quotient.induction_on with
  | H f => rfl

end Fibre

section Unipotent

/-- `ℚ³`. -/
abbrev V3 : Type := Fin 3 → ℚ

/-- The standard flag: `stdFlag i = ⟨e_j | j < i⟩`. -/
def stdFlag : ℕ →o Submodule ℚ V3 where
  toFun i := ⨅ (j : Fin 3) (_ : i ≤ (j : ℕ)),
    LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 ↦ ℚ) j)
  monotone' _ _ h := iInf_mono fun _ ↦ iInf_mono' fun hj ↦ ⟨h.trans hj, le_rfl⟩

theorem mem_stdFlag {i : ℕ} {v : V3} : v ∈ stdFlag i ↔ ∀ j : Fin 3, i ≤ (j : ℕ) → v j = 0 := by
  show v ∈ (⨅ (j : Fin 3) (_ : i ≤ (j : ℕ)),
    LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 ↦ ℚ) j)) ↔ _
  simp [Submodule.mem_iInf]

/-- The transvection `v ↦ v + v_b e_a`. -/
def transv (a b : Fin 3) (hab : a ≠ b) : V3 ≃ₗ[ℚ] V3 where
  toFun v := v + Pi.single a (v b)
  invFun v := v - Pi.single a (v b)
  map_add' v w := by
    funext j; simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> ring
  map_smul' c v := by
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, RingHom.id_apply]
    split_ifs <;> ring
  left_inv v := by
    funext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, if_neg hab.symm]
    split_ifs <;> ring
  right_inv v := by
    funext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, if_neg hab.symm]
    split_ifs <;> ring

/-- Agreement: `N_{k,D}` is Canon's `LinearEquiv.unipotentSubgroup` (`Uniformization`, definition
rt-def-unipotent-group-scheme-n-k-d-y-group-indscheme-n-k-d-y) of the flag `0 ⊂ M_1 ⊂ ⋯ ⊂ M_k ⊂ M`.
Catalogue: rt-def-subgroups-n-k-d-n-k-d-unipotent-group-n-k-d-associated-group. -/
theorem flagUnipotent_eq_unipotentSubgroup {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] (F : ℕ →o Submodule A M) (k : ℕ) :
    LinearEquiv.flagUnipotent F k = LinearEquiv.unipotentSubgroup (Submodule.truncFlag F k) :=
  rfl

/-- `''N_{k,D} = N_{k-1,D}` (identity on `M/M_{k-1}` is strict upper-triangularity for
`0 ⊂ M_1 ⊂ ⋯ ⊂ M_{k-1} ⊂ M`); at `k = 0` both sides are `1`.
Catalogue: rt-def-subgroups-n-k-d-n-k-d-unipotent-group-n-k-d-associated-group. -/
theorem flagUnipotentQuot_eq_flagUnipotent_pred {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] (F : ℕ →o Submodule A M) (k : ℕ) :
    LinearEquiv.flagUnipotentQuot F k = LinearEquiv.flagUnipotent F (k - 1) := by
  set G := Submodule.truncFlag F k
  set G' := Submodule.truncFlag F (k - 1)
  have heq : ∀ j ≤ k - 1, G' j = G j := fun j hj ↦ by
    show (if j = 0 then ⊥ else if j ≤ k - 1 then F j else ⊤) =
      (if j = 0 then ⊥ else if j ≤ k then F j else ⊤)
    split_ifs <;> first | rfl | omega
  have htop : G' (k - 1 + 1) = ⊤ := by
    show (if k - 1 + 1 = 0 then ⊥ else if k - 1 + 1 ≤ k - 1 then F (k - 1 + 1) else ⊤) = ⊤
    rw [if_neg (by omega), if_neg (by omega)]
  ext g
  constructor
  · intro hg i m hm
    have hg' := inv_mem (s := LinearEquiv.flagUnipotentQuot F k) hg
    by_cases hi : i + 1 ≤ k - 1
    · rw [heq _ hi] at hm
      rw [heq _ (by omega)]
      exact hg.1 i m hm
    · have hle : G (k - 1) ≤ G' i := (heq _ le_rfl).symm.le.trans (G'.monotone (by omega))
      exact ⟨hle (hg.2 m), hle (hg'.2 m)⟩
  · intro hg
    have hall : ∀ m, g m - m ∈ G (k - 1) ∧ g.symm m - m ∈ G (k - 1) := fun m ↦ by
      rw [← heq _ le_rfl]
      exact hg (k - 1) m (by rw [htop]; exact Submodule.mem_top)
    refine ⟨fun i m hm ↦ ?_, fun m ↦ (hall m).1⟩
    by_cases hi : i + 1 ≤ k - 1
    · rw [← heq _ hi] at hm
      rw [← heq _ (by omega)]
      exact hg i m hm
    · have hle : G (k - 1) ≤ G i := G.monotone (by omega)
      exact ⟨hle (hall m).1, hle (hall m).2⟩

/-- Degenerate `k = 0` (flag `0 ⊂ M`): `N_{0,D}` is trivial.
Catalogue: rt-def-subgroups-n-k-d-n-k-d-unipotent-group-n-k-d-associated-group. -/
theorem flagUnipotent_zero {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (F : ℕ →o Submodule A M) : LinearEquiv.flagUnipotent F 0 = ⊥ := by
  have ht : ∀ i, Submodule.truncFlag F 0 i = if i = 0 then ⊥ else if i ≤ 0 then F i else ⊤ :=
    fun _ ↦ rfl
  refine eq_bot_iff.2 fun g hg ↦ Subgroup.mem_bot.2 (LinearEquiv.ext fun m ↦ ?_)
  have h := (hg 0 m (by rw [ht]; simp)).1
  rw [ht] at h
  simpa [sub_eq_zero] using h

/-- `'N_{k,D} ≅ Hom(M/M_k, M_k)` is abelian.
Catalogue: rt-def-subgroups-n-k-d-n-k-d-unipotent-group-n-k-d-associated-group. -/
theorem flagUnipotentSub_comm {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (F : ℕ →o Submodule A M) (k : ℕ) {g h : M ≃ₗ[A] M} (hg : g ∈ LinearEquiv.flagUnipotentSub F k)
    (hh : h ∈ LinearEquiv.flagUnipotentSub F k) : g * h = h * g := by
  obtain ⟨hgN, hgF⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨hhN, hhF⟩ := Subgroup.mem_inf.1 hh
  have top : ∀ m : M, m ∈ Submodule.truncFlag F k (k + 1) := fun m ↦ by
    rw [show Submodule.truncFlag F k (k + 1) =
      if k + 1 = 0 then ⊥ else if k + 1 ≤ k then F (k + 1) else ⊤ from rfl]
    simp
  ext m
  have e1 : g (h m - m) = h m - m :=
    (mem_fixingSubgroup_iff (M ≃ₗ[A] M)).1 hgF _ (hhN k m (top m)).1
  have e2 : h (g m - m) = g m - m :=
    (mem_fixingSubgroup_iff (M ≃ₗ[A] M)).1 hhF _ (hgN k m (top m)).1
  rw [map_sub] at e1 e2
  rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, eq_add_of_sub_eq e1, eq_add_of_sub_eq e2]
  abel

/-- For `0 ⊂ ⟨e₀⟩ ⊂ ⟨e₀, e₁⟩ ⊂ ℚ³` (`k = 2`), `'N ∩ ''N ≠ 1`: it contains
`e₂ ↦ e₂ + e₀` (`'N ∩ ''N ≅ Hom(M/M_k, M_{k-1})`).
Catalogue: rt-def-subgroups-n-k-d-n-k-d-unipotent-group-n-k-d-associated-group. -/
theorem flagUnipotentSub_inf_quot_ne_bot :
    LinearEquiv.flagUnipotentSub stdFlag 2 ⊓ LinearEquiv.flagUnipotentQuot stdFlag 2 ≠ ⊥ := by
  set g := transv 0 2 (by decide)
  have ht : ∀ i, Submodule.truncFlag stdFlag 2 i =
      if i = 0 then ⊥ else if i ≤ 2 then stdFlag i else ⊤ := fun _ ↦ rfl
  have hs : ∀ (x : ℚ) (i : ℕ), i ≠ 0 →
      Pi.single (0 : Fin 3) x ∈ Submodule.truncFlag stdFlag 2 i := by
    intro x i hi
    rw [ht, if_neg hi]
    split_ifs
    · rw [mem_stdFlag]
      intro j hj
      rw [Pi.single_apply, if_neg fun h ↦ hi (by subst h; simpa using hj)]
    · exact Submodule.mem_top
  have hd : ∀ m : V3, g m - m = Pi.single 0 (m 2) := fun m ↦ add_sub_cancel_left _ _
  have hd' : ∀ m : V3, g.symm m - m = Pi.single 0 (-(m 2)) := fun m ↦ by
    rw [Pi.single_neg]; exact sub_sub_cancel_left _ _
  have hN : g ∈ LinearEquiv.flagUnipotent stdFlag 2 := by
    intro i m hm
    rw [hd, hd']
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have h1 : m ∈ stdFlag 1 := by rw [ht] at hm; simpa using hm
      have h2 : m 2 = 0 := mem_stdFlag.1 h1 2 (by decide)
      simp [h2]
    · exact ⟨hs _ _ hi.ne', hs _ _ hi.ne'⟩
  have hF : g ∈ fixingSubgroup (V3 ≃ₗ[ℚ] V3) (Submodule.truncFlag stdFlag 2 2 : Set V3) := by
    rw [mem_fixingSubgroup_iff]
    intro y hy
    have h1 : y ∈ stdFlag 2 := by rw [SetLike.mem_coe, ht] at hy; simpa using hy
    have h2 : y 2 = 0 := mem_stdFlag.1 h1 2 (by decide)
    rw [LinearEquiv.smul_def]
    show y + Pi.single 0 (y 2) = y
    rw [h2, Pi.single_zero, add_zero]
  have hQ : g ∈ LinearEquiv.flagUnipotentQuot stdFlag 2 :=
    (⟨hN, fun m ↦ by rw [hd]; exact hs _ _ (by decide)⟩ : g ∈ LinearEquiv.flagUnipotent stdFlag 2 ∧
      ∀ m, g m - m ∈ Submodule.truncFlag stdFlag 2 (2 - 1))
  have hne : g ≠ 1 := fun h ↦ by
    have := congrArg (fun f : V3 ≃ₗ[ℚ] V3 ↦ f (Pi.single 2 1) 0) h
    change ((Pi.single (2 : Fin 3) (1 : ℚ) : V3) +
      Pi.single (0 : Fin 3) ((Pi.single (2 : Fin 3) (1 : ℚ) : V3) 2) : V3) 0 =
      (Pi.single (2 : Fin 3) (1 : ℚ) : V3) 0 at this
    simp at this
  intro h
  have hm : g ∈ LinearEquiv.flagUnipotentSub stdFlag 2 ⊓ LinearEquiv.flagUnipotentQuot stdFlag 2 :=
    Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨hN, hF⟩, hQ⟩
  rw [h] at hm
  exact hne (Subgroup.mem_bot.1 hm)

/-- Non-instance: `e₂ ↦ e₂ + e₁` lies in `N_{2,D}` but is not the identity on `M/M_1`: not in `''N`.
Catalogue: rt-def-subgroups-n-k-d-n-k-d-unipotent-group-n-k-d-associated-group. -/
theorem transv12_not_mem_flagUnipotentQuot :
    transv 1 2 (by decide) ∉ LinearEquiv.flagUnipotentQuot stdFlag 2 := by
  intro h
  have ht : ∀ i, Submodule.truncFlag stdFlag 2 i =
      if i = 0 then ⊥ else if i ≤ 2 then stdFlag i else ⊤ := fun _ ↦ rfl
  obtain ⟨-, h2⟩ := h
  have := h2 (Pi.single (2 : Fin 3) (1 : ℚ))
  have e : transv 1 2 (by decide) (Pi.single (2 : Fin 3) (1 : ℚ)) - Pi.single (2 : Fin 3) (1 : ℚ) =
      Pi.single (1 : Fin 3) (1 : ℚ) := by
    show (Pi.single (2 : Fin 3) (1 : ℚ) : V3) +
      Pi.single (1 : Fin 3) ((Pi.single (2 : Fin 3) (1 : ℚ) : V3) 2) -
        (Pi.single (2 : Fin 3) (1 : ℚ) : V3) = _
    simp
  rw [e] at this
  have h1 : Pi.single (1 : Fin 3) (1 : ℚ) ∈ stdFlag 1 := by rw [ht] at this; simpa using this
  simpa using mem_stdFlag.1 h1 1 (by decide)

/-- Non-instance: `e₁ ↦ e₁ + e₀` fixes `M_1 = ⟨e₀⟩` but not `M_2 = ⟨e₀, e₁⟩`: not in `'N`.
Catalogue: rt-def-subgroups-n-k-d-n-k-d-unipotent-group-n-k-d-associated-group. -/
theorem transv01_not_mem_flagUnipotentSub :
    transv 0 1 (by decide) ∉ LinearEquiv.flagUnipotentSub stdFlag 2 := by
  intro h
  have ht : ∀ i, Submodule.truncFlag stdFlag 2 i =
      if i = 0 then ⊥ else if i ≤ 2 then stdFlag i else ⊤ := fun _ ↦ rfl
  obtain ⟨-, hF⟩ := Subgroup.mem_inf.1 h
  have hy : Pi.single (1 : Fin 3) (1 : ℚ) ∈ (Submodule.truncFlag stdFlag 2 2 : Set V3) := by
    rw [SetLike.mem_coe, ht, if_neg (by decide), if_pos le_rfl, mem_stdFlag]
    intro j hj
    rw [Pi.single_apply, if_neg]
    rintro rfl
    simp at hj
  have := congrFun ((mem_fixingSubgroup_iff (V3 ≃ₗ[ℚ] V3)).1 hF _ hy) 0
  change ((Pi.single (1 : Fin 3) (1 : ℚ) : V3) +
    Pi.single (0 : Fin 3) ((Pi.single (1 : Fin 3) (1 : ℚ) : V3) 1) : V3) 0 =
    (Pi.single (1 : Fin 3) (1 : ℚ) : V3) 0 at this
  simp at this

end Unipotent

section FunctionModel

/-- An object of the function-level model over `X`: a degree `ofAdd d` and a trace function. -/
abbrev FnModel (X : Type) : Type := Multiplicative ℤ × (X → ℚ)

/-- `f^*` in the model, `(d, φ) ↦ (d, φ ∘ f)`, as a monoid map. -/
def fnPull {X Y : Type} (f : X ⟶ Y) : FnModel Y →* FnModel X :=
  (MonoidHom.id _).prodMap (MonoidHom.pi fun x => Pi.evalMonoidHom (fun _ : Y => ℚ) (f x))

/-- The shift `[n]` of the model, `(ofAdd d, φ) ↦ (ofAdd (d − n), φ)`. -/
def fnShift (X : Type) : ShiftMkCore (Discrete (FnModel X)) ℤ where
  F n := Discrete.functor fun p => ⟨(Multiplicative.ofAdd (-n) * p.1, p.2)⟩
  zero := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext
    (show Multiplicative.ofAdd (-(0 : ℤ)) * p.as.1 = p.as.1 by simp) rfl))
  add n m := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext
    (show Multiplicative.ofAdd (-(n + m)) * p.as.1 =
        Multiplicative.ofAdd (-m) * (Multiplicative.ofAdd (-n) * p.as.1) by
      rw [← mul_assoc, ← ofAdd_add, neg_add, add_comm]) rfl))
  assoc_hom_app _ _ _ _ := Subsingleton.elim _ _
  zero_add_hom_app _ _ := Subsingleton.elim _ _
  add_zero_hom_app _ _ := Subsingleton.elim _ _

/-- The function-level model of a sheaf formalism on types (sheaf–function dictionary): `D(X)`
is degrees and trace functions, `⊗` adds degrees and multiplies functions, `f^*` precomposes,
`f_!` sums over the fibres. -/
def fnFormalism : ShriekSheafFormalism (Type) where
  D X := Discrete (FnModel X)
  hasShift X := hasShiftMk _ _ (fnShift X)
  pull f := Discrete.monoidalFunctor (fnPull f)
  pushShriek f := Discrete.functor fun p => ⟨(p.1, fun y => ∑ᶠ x ∈ {x | f x = y}, p.2 x)⟩
  pullId _ := Discrete.natIso fun _ => Iso.refl _
  pullComp _ _ := Discrete.natIso fun _ => Iso.refl _
  pushShriekId _ := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext rfl
    (funext fun y => by simp)))

/-- The Whittaker coefficient `h_d(1, 2) = 1 + 2 + ⋯ + 2^d = 2^{d+1} - 1`: the trace of
Frobenius on `W^d_E` for an unramified rank-2 `E` with Frobenius eigenvalues `1, 2`. -/
def whitCoeff (d : ℕ) : ℚ := 2 ^ (d + 1) - 1

/-- The component `ι_d : Q^d = * → Q = ℕ`, `* ↦ d`. -/
def compIncl (d : ℕ) : PUnit ⟶ ℕ := ↾fun _ => d

/-- `W^d_E` on `Q^d = *`: degree `0`, trace `h_d(1, 2)`. -/
def whitComp (d : ℕ) : fnFormalism.D PUnit := (⟨(1, fun _ => whitCoeff d)⟩ : Discrete _)

/-- FGV's `W_E` on `Q = ⊔_d Q^d` (`Q^d = {d} ⊂ ℕ`) in the function-level sheaf formalism: the
trace function `d ↦ 2^{d+1} - 1` in degree `0`, whose restriction to each `Q^d` is `W^d_E`.
Catalogue: rt-con-sheaf-w-e-q-morphism-aut-e. -/
def whittakerSheafModel : WhittakerSheaf fnFormalism compIncl whitComp where
  obj := (⟨(1, whitCoeff)⟩ : Discrete _)
  restrictIso _ := Iso.refl _

/-- The model is not constant: `W_E` has trace `1` on `Q^0` and `3` on `Q^1`.
Catalogue: rt-con-sheaf-w-e-q-morphism-aut-e. -/
theorem whittakerSheafModel_trace :
    whittakerSheafModel.obj.as.2 0 = 1 ∧ whittakerSheafModel.obj.as.2 1 = 3 := by
  constructor <;> norm_num [whittakerSheafModel, whitCoeff]

end FunctionModel

end WhittakerSanity

