import Canon.Lemmas.ComplementaryLemmas.BlockCharacters.CanonicalExtension
import Canon.Lemmas.ComplementaryLemmas.BlockCharacters.LinearExtension
import Canon.Lemmas.ComplementaryLemmas.BlockCharacters.TwoExtensions
import Canon.RepresentationTheory.Modular.Isotypy
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

open MonoidAlgebra

universe v

variable {O k : Type*} [CommRing O] [CommRing k] {π : O →+* k} {ℓ : ℕ} {G H : Type*} [Group G]
  [Group H]

local notation "C₂" => Multiplicative (ZMod 2)
local notation "t₂" => (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2))

/-- The Brauer map kills `0`.
Catalogue: rt-def-subgroup-controlling-fusion-subpairs-block. -/
theorem brauerMap_zero_eq (P J : Subgroup G) : brauerMap P J (0 : k[G]) = 0 := by
  simp [brauerMap, Finsupp.filter_zero]

namespace BrauerPair
variable {e : O[G]}

/-- Non-instance: the element `0` has no subpairs (`Br_P(0) ε̄ = 0 ≠ ε̄`).
Catalogue: rt-def-subgroup-controlling-fusion-subpairs-block. -/
theorem false_of_zero (s : BrauerPair π ℓ (0 : O[G])) : False :=
  s.ne_zero (by simpa [brauerMap_zero_eq] using s.brauer_mul.symm)

/-- Degenerate: for `ℓ = 1` the group of a subpair is trivial (`1`-groups are trivial).
Catalogue: rt-def-subgroup-controlling-fusion-subpairs-block. -/
theorem P_eq_bot_of_one (s : BrauerPair π 1 e) : s.P = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  obtain ⟨n, hn⟩ := s.isPGroup ⟨g, hg⟩
  rw [one_pow, pow_one] at hn
  simpa using congrArg Subtype.val hn

/-- Conjugation by `1` fixes a subpair.
Catalogue: rt-def-subgroup-controlling-fusion-subpairs-block. -/
theorem isConj_one (s : BrauerPair π ℓ e) : s.IsConj 1 s := by
  refine ⟨?_, ?_⟩
  · ext g; simp [Subgroup.mem_map]
  · simp only [inv_one, map_one, one_mul, mul_one]

/-- Composition of conjugations: `ᵍs = t`, `ʰt = u` give `ʰᵍs = u`.
Catalogue: rt-def-subgroup-controlling-fusion-subpairs-block. -/
theorem IsConj.trans {g h : G} {s t u : BrauerPair π ℓ e} (hst : s.IsConj g t)
    (htu : t.IsConj h u) : s.IsConj (h * g) u := by
  refine ⟨?_, ?_⟩
  · rw [htu.1, hst.1, Subgroup.map_map]
    congr 1
    ext x
    simp [MulAut.conj_apply, mul_assoc]
  · rw [htu.2, hst.2]
    simp only [mul_inv_rev, map_mul, mul_assoc]

/-- Subpair inclusion is reflexive.
Catalogue: rt-def-subgroup-controlling-fusion-subpairs-block. -/
theorem le_refl' (s : BrauerPair π ℓ e) : s ≤ s := Relation.ReflTransGen.refl

/-- Subpair inclusion `s ≤ t` forces `s.P ≤ t.P`.
Catalogue: rt-def-subgroup-controlling-fusion-subpairs-block. -/
theorem P_le_of_le {s t : BrauerPair π ℓ e} (h : s ≤ t) : s.P ≤ t.P := by
  change Relation.ReflTransGen NormalLE s t at h
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact ih.trans hbc.1

/-- `1 ∈ N_G(P, e_P)`.
Catalogue: rt-def-group-aut-e-f. -/
theorem one_mem_transporter (s : BrauerPair π ℓ e) : (1 : G) ∈ s.transporter s :=
  ⟨s, isConj_one s, le_refl' s⟩

/-- An element of the transporter `N_G(s, t)` conjugates `P` into `Q`.
Catalogue: rt-def-group-aut-e-f. -/
theorem map_le_of_mem_transporter {s t : BrauerPair π ℓ e} {g : G} (hg : g ∈ s.transporter t) :
    s.P.map (MulAut.conj g).toMonoidHom ≤ t.P := by
  obtain ⟨s', hc, hle⟩ := hg
  rw [← hc.1]
  exact P_le_of_le hle

/-- The identity is a Brauer-category endomorphism of every subpair.
Catalogue: rt-def-standing-fusion-hypotheses-pair-blocks-common-defect-group. -/
theorem id_mem_fusionMaps {D : Type*} [Group D] (j : D →* G) (s : BrauerPair π ℓ e) :
    id ∈ s.fusionMaps j s :=
  ⟨1, one_mem_transporter s, fun u _ => by simp⟩

/-- No morphisms `s → t` in the Brauer category when the transporter is empty.
Catalogue: rt-def-standing-fusion-hypotheses-pair-blocks-common-defect-group. -/
theorem fusionMaps_eq_empty {D : Type*} [Group D] (j : D →* G) {s t : BrauerPair π ℓ e}
    (h : s.transporter t = ∅) : s.fusionMaps j t = ∅ := by
  ext φ
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨g, hg, -⟩
  rw [h] at hg
  exact hg

end BrauerPair

/-- Non-instance: `(K, 0)` controls the fusion of no `(G, e)` that has a subpair (C2).
Catalogue: rt-def-subgroup-controlling-fusion-subpairs-block. -/
theorem isEmpty_of_controlsBrauerPairFusion_zero {K : Subgroup G} {e : O[G]}
    (h : ControlsBrauerPairFusion π ℓ K 0 e) : IsEmpty (BrauerPair π ℓ e) := by
  obtain ⟨γ, -, -, -, hC2, -⟩ := h
  exact ⟨fun t => by obtain ⟨g, s, -⟩ := hC2 t; exact BrauerPair.false_of_zero s⟩

/-- Characterisation: under fusion control every subpair's group is `G`-conjugate into `K`.
Catalogue: rt-def-subgroup-controlling-fusion-subpairs-block. -/
theorem exists_le_map_conj_of_controlsBrauerPairFusion {K : Subgroup G} {f : O[K]} {e : O[G]}
    (h : ControlsBrauerPairFusion π ℓ K f e) (t : BrauerPair π ℓ e) :
    ∃ g : G, t.P ≤ K.map (MulAut.conj g).toMonoidHom := by
  obtain ⟨γ, -, hP, -, hC2, -⟩ := h
  obtain ⟨g, s, hc⟩ := hC2 t
  refine ⟨g, ?_⟩
  rw [hc.1, hP]
  exact Subgroup.map_mono (Subgroup.map_subtype_le _)

namespace FusionHypotheses
variable {e : O[G]} {f : O[H]} (hyp : FusionHypotheses π ℓ e f)

/-- The common defect group is an `ℓ`-group.
Catalogue: rt-def-standing-fusion-hypotheses-pair-blocks-common-defect-group. -/
theorem isPGroup_D : IsPGroup ℓ hyp.D := by
  have h := (hyp.pairG ⊤).isPGroup
  rw [hyp.pairG_P, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at h
  exact h

/-- `1 ∈ Aut_{e,f}(P)`.
Catalogue: rt-def-group-aut-e-f. -/
theorem one_mem_autEF (P : Subgroup hyp.D) : 1 ∈ hyp.autEF P :=
  ⟨id, BrauerPair.id_mem_fusionMaps _ _, fun _ => rfl⟩

/-- `Aut_{e,f}(P)` computed from `N_H(P, f_P)` is the same group (hypotheses 4.2).
Catalogue: rt-def-group-aut-e-f. -/
theorem autEF_eq_H (P : Subgroup hyp.D) : hyp.autEF P =
    {σ | ∃ φ ∈ (hyp.pairH P).fusionMaps hyp.ι (hyp.pairH P), ∀ u : P, (σ u : hyp.D) = φ u} := by
  unfold FusionHypotheses.autEF
  rw [hyp.fusionMaps_eq]

end FusionHypotheses

/-- Degenerate: for `ℓ = 1` the only Brauer element is `x = 1`.
Catalogue: rt-def-generalized-decomposition-map. -/
theorem BrauerElement.x_eq_one {e : O[G]} (a : BrauerElement π 1 e) : a.x = 1 := by
  have h := BrauerPair.P_eq_bot_of_one a.toBrauerPair
  rw [a.P_eq, Subgroup.zpowers_eq_bot] at h
  exact h

/-- `x` lies in the group `P = ⟨x⟩` of its subpair.
Catalogue: rt-def-generalized-decomposition-map. -/
theorem BrauerElement.x_mem {e : O[G]} (a : BrauerElement π ℓ e) : a.x ∈ a.P := by
  rw [a.P_eq]; exact Subgroup.mem_zpowers _

/-- `d_{(x, 0)} = 0`: the map sees only the `ε`-component.
Catalogue: rt-def-generalized-decomposition-map. -/
theorem decompositionMap_zero (K : Type*) [Field K] [Algebra O K] (x : G) (P : Subgroup G) :
    decompositionMap ℓ K x (0 : O[Subgroup.centralizer (P : Set G)]) = 0 := by
  ext α c; simp [decompositionMap]

/-- Every element centralizes the trivial subgroup.
Catalogue: rt-def-generalized-decomposition-map. -/
theorem mem_centralizer_bot (g : G) : g ∈ Subgroup.centralizer ((⊥ : Subgroup G) : Set G) := by
  simp [Subgroup.mem_centralizer_iff]

/-- Test (`C₂`, `ℓ = 2`): `d_{(t,1)}(α)(1) = α(t)`.
Catalogue: rt-def-generalized-decomposition-map. -/
theorem decompositionMap_one_apply_one (α : C₂ → ℚ) :
    decompositionMap 2 ℚ t₂ (1 : ℚ[Subgroup.centralizer ((⊥ : Subgroup C₂) : Set C₂)]) α 1 =
      α t₂ := by
  simp [decompositionMap, IsPRegular, one_def, Finsupp.sum_single_index]

/-- Test (`C₂`, `ℓ = 2`): `d_{(1,1)}(α)` vanishes at the `2`-singular element `t`.
Catalogue: rt-def-generalized-decomposition-map. -/
theorem decompositionMap_apply_singular (α : C₂ → ℚ) :
    decompositionMap 2 ℚ (1 : C₂) (1 : ℚ[Subgroup.centralizer ((⊥ : Subgroup C₂) : Set C₂)]) α
      ⟨t₂, mem_centralizer_bot _⟩ = 0 := by
  have h : ¬ IsPRegular 2 (⟨t₂, mem_centralizer_bot _⟩ :
      Subgroup.centralizer ((⊥ : Subgroup C₂) : Set C₂)) := by
    unfold IsPRegular
    rw [Subgroup.orderOf_mk, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    decide
  simp [decompositionMap, h]

section LinearExtension

/-- `I^♮` restricts to `I` on `R_K(H, f)`.
Catalogue: rt-def-isotypie. -/
theorem PerfectIsometry.linearExtension_apply {K : Type*} [Field K] [Fintype G] [Fintype H]
    {O' : Subring K} {p : ℕ} {e : K[G]} {f : K[H]} (I : PerfectIsometry O' p e f)
    (β : blockCharacters f) : I.linearExtension β = (I.toAddEquiv β : G → K) := by
  rw [linearExtension]
  split_ifs with h
  · exact h.choose_spec.1.1 β
  · exact (I.exists_perfect_character.choose_spec.2.2 β).symm

end LinearExtension

/-- `I^♮` maps `R_K(H, f)` into `R_K(G, e)`.
Catalogue: rt-def-isotypie. -/
theorem PerfectIsometry.linearExtension_mem {K : Type*} [Field K] [Fintype G] [Fintype H]
    {O' : Subring K} {p : ℕ} {e : K[G]} {f : K[H]} (I : PerfectIsometry O' p e f)
    (β : blockCharacters f) : I.linearExtension β ∈ blockCharacters e := by
  rw [I.linearExtension_apply]; exact (I.toAddEquiv β).2

open scoped Classical

namespace FusionHypotheses
variable {e : O[G]} {f : O[H]} (hyp : FusionHypotheses π ℓ e f) (K : Type*) [Field K]
  [Algebra O K]

/-- The zero map is compatible with fusion (local system `0`).
Catalogue: rt-def-fusion-compatible-linear-map-local-system. -/
theorem isFusionCompatible_zero [Fintype G] [Fintype H] : hyp.IsFusionCompatible K 0 :=
  ⟨⟨fun _ _ => 0, fun _ _ _ _ _ _ => by simp⟩⟩

/-- A local system gives the compatibility at the trivial subgroup `P = 1 = ⟨1⟩`.
Catalogue: rt-def-fusion-compatible-linear-map-local-system. -/
theorem LocalSystem.comm_bot [Fintype G] [Fintype H] {K : Type*} [Field K] [Algebra O K]
    {hyp : FusionHypotheses π ℓ e f}
    {I : blockClassFunctions (mapRingHom H (algebraMap O K) f) →ₗ[K]
      blockClassFunctions (mapRingHom G (algebraMap O K) e)}
    (L : hyp.LocalSystem K I) (hP : IsCyclic (⊥ : Subgroup hyp.D)) (β)
    (hβ : decompositionMap ℓ K (hyp.ι 1) (hyp.pairH ⊥).block β.1 ∈
      blockClassFunctionsRegular ℓ (mapRingHom _ (algebraMap O K) (hyp.pairH ⊥).block)) :
    decompositionMap ℓ K ((1 : hyp.D) : G) (hyp.pairG ⊥).block (I β).1 = (L.map ⊥ hP ⟨_, hβ⟩).1 :=
  L.comm ⊥ hP 1 (by simp) β hβ

/-- An isotypy satisfies the compatibility at the trivial subgroup `P = 1`, on all of `CF(H,f;K)`.
Catalogue: rt-def-isotypie. -/
theorem Isotypy.comm_bot [Fintype G] [Fintype H] {K : Type*} [Field K] [Algebra O K]
    {hyp : FusionHypotheses π ℓ e f}
    (T : hyp.Isotypy K) (hP : IsCyclic (⊥ : Subgroup hyp.D)) (β : H → K)
    (hβ : β ∈ blockClassFunctions (mapRingHom H (algebraMap O K) f)) :
    decompositionMap ℓ K ((1 : hyp.D) : G) (hyp.pairG ⊥).block
        (T.toPerfectIsometry.linearExtension β) =
      (T.localIso ⊥ hP).linearExtension (decompositionMap ℓ K (hyp.ι 1) (hyp.pairH ⊥).block β) :=
  T.comm ⊥ hP 1 (by simp) β hβ

/-- Two local systems of the same `I` agree on the image of `d^H` (both are `d^G ∘ I` there).
Catalogue: rt-def-fusion-compatible-linear-map-local-system. -/
theorem LocalSystem.map_eq [Fintype G] [Fintype H] {K : Type*} [Field K] [Algebra O K]
    {hyp : FusionHypotheses π ℓ e f}
    {I : blockClassFunctions (mapRingHom H (algebraMap O K) f) →ₗ[K]
      blockClassFunctions (mapRingHom G (algebraMap O K) e)}
    (L L' : hyp.LocalSystem K I) (P : Subgroup hyp.D) (hP : IsCyclic P) (u : hyp.D)
    (hu : P = Subgroup.zpowers u) (β : blockClassFunctions (mapRingHom H (algebraMap O K) f))
    (hβ : decompositionMap ℓ K (hyp.ι u) (hyp.pairH P).block β.1 ∈
      blockClassFunctionsRegular ℓ (mapRingHom _ (algebraMap O K) (hyp.pairH P).block)) :
    L.map P hP ⟨_, hβ⟩ = L'.map P hP ⟨_, hβ⟩ :=
  Subtype.ext ((L.comm P hP u hu β hβ).symm.trans (L'.comm P hP u hu β hβ))

/-- The recursive isotypy at `P = 1` gives the compatibility for every `x ∈ D`.
Catalogue: rt-def-recursive-definition-isotypy. -/
theorem RecursiveIsotypy.comm_bot [Fintype G] [Fintype H] {K : Type*} [Field K] [Algebra O K]
    {hyp : FusionHypotheses π ℓ e f} (R : hyp.RecursiveIsotypy K) (x : hyp.D) (β)
    (hβ : β ∈ blockClassFunctions (mapRingHom _ (algebraMap O K) (hyp.pairH ⊥).block)) :
    decompositionMap ℓ K (x : G) (hyp.pairG (⊥ ⊔ Subgroup.zpowers x)).block
        (Function.extend Subtype.val ((R.iso ⊥).linearExtension β) 0) =
      (R.iso (⊥ ⊔ Subgroup.zpowers x)).linearExtension (decompositionMap ℓ K (hyp.ι x)
        (hyp.pairH (⊥ ⊔ Subgroup.zpowers x)).block (Function.extend Subtype.val β 0)) :=
  R.comm ⊥ x (by simp [Subgroup.mem_centralizer_iff]) β hβ

/-- Recursive isotypies with the same `I_P` have the same `I_{P⟨x⟩}^♮` on `d(CF(C_H(P), f_P))`.
Catalogue: rt-def-recursive-definition-isotypy. -/
theorem RecursiveIsotypy.linearExtension_eq_of_iso_eq [Fintype G] [Fintype H] {K : Type*}
    [Field K] [Algebra O K] {hyp : FusionHypotheses π ℓ e f} (R R' : hyp.RecursiveIsotypy K)
    (P : Subgroup hyp.D) (h : R.iso P = R'.iso P) (x : hyp.D)
    (hx : x ∈ Subgroup.centralizer (P : Set hyp.D)) (β)
    (hβ : β ∈ blockClassFunctions (mapRingHom _ (algebraMap O K) (hyp.pairH P).block)) :
    (R.iso (P ⊔ Subgroup.zpowers x)).linearExtension (decompositionMap ℓ K (hyp.ι x)
        (hyp.pairH (P ⊔ Subgroup.zpowers x)).block (Function.extend Subtype.val β 0)) =
      (R'.iso (P ⊔ Subgroup.zpowers x)).linearExtension (decompositionMap ℓ K (hyp.ι x)
        (hyp.pairH (P ⊔ Subgroup.zpowers x)).block (Function.extend Subtype.val β 0)) := by
  rw [← R.comm P x hx β hβ, ← R'.comm P x hx β hβ, h]

/-- The `e`-Brauer element `(z, e_⟨z⟩)` of `z ∈ D`.
Catalogue: rt-def-conjugate-brauer-elements. -/
def brauerElementG (z : hyp.D) : BrauerElement π ℓ e :=
  { hyp.pairG (Subgroup.zpowers z) with
    x := z
    P_eq := by rw [hyp.pairG_P, MonoidHom.map_zpowers]; rfl }

/-- The `f`-Brauer element `(ι z, f_⟨z⟩)` of `z ∈ D`.
Catalogue: rt-def-conjugate-brauer-elements. -/
def brauerElementH (z : hyp.D) : BrauerElement π ℓ f :=
  { hyp.pairH (Subgroup.zpowers z) with
    x := hyp.ι z
    P_eq := by rw [hyp.pairH_P, MonoidHom.map_zpowers] }

/-- `(z, e_⟨z⟩)` and `(z, f_⟨z⟩)` are conjugate Brauer elements.
Catalogue: rt-def-conjugate-brauer-elements. -/
theorem isConjBrauerElement_self (z : hyp.D) :
    hyp.IsConjBrauerElement (hyp.brauerElementG z) (hyp.brauerElementH z) :=
  ⟨z, ⟨1, by simp [brauerElementG], BrauerPair.isConj_one _⟩, 1, by simp [brauerElementH],
    BrauerPair.isConj_one _⟩

/-- A Brauer element conjugate to one of `H` has its element `G`-conjugate into `D`.
Catalogue: rt-def-conjugate-brauer-elements. -/
theorem exists_conj_mem_D_of_isConjBrauerElement {a : BrauerElement π ℓ e}
    {b : BrauerElement π ℓ f} (h : hyp.IsConjBrauerElement a b) :
    ∃ g : G, g * a.x * g⁻¹ ∈ hyp.D := by
  obtain ⟨z, ⟨g, hg, -⟩, -⟩ := h
  exact ⟨g, hg ▸ z.2⟩

/-- The link makes `M` nonzero: `M ≅ equiv(O H f)` and `O H f ≠ 0` (`f ≠ 0`).
Catalogue: rt-def-fusion-compatible-equivalence. -/
theorem FusionCompatibleEquivalence.nontrivial_M (F : FusionCompatibleEquivalence hyp) :
    Nontrivial F.M := by
  by_contra hM
  rw [not_nontrivial_iff_subsingleton] at hM
  have hX : Subsingleton (F.equiv.functor.obj
      (ModuleCat.of _ hyp.isBlockH.isIdempotentElem.Corner)) := F.link.injective.subsingleton
  have hZ := (F.equiv.inverse.map_isZero (ModuleCat.isZero_of_subsingleton _)).of_iso
    (F.equiv.unitIso.app (ModuleCat.of _ hyp.isBlockH.isIdempotentElem.Corner))
  have hC := ModuleCat.subsingleton_of_isZero hZ
  exact hyp.isBlockH.ne_zero (congrArg Subtype.val (@Subsingleton.elim
    hyp.isBlockH.isIdempotentElem.Corner hC 1 0))

end FusionHypotheses

/-- Blocks of the same type satisfy hypotheses 4.2.
Catalogue: rt-def-isotypie. -/
theorem SameType.nonempty_fusionHypotheses [Fintype G] [Fintype H] {K : Type*} [Field K]
    [Algebra O K] {e : O[G]}
    {f : O[H]} (h : SameType π ℓ K e f) : Nonempty (FusionHypotheses π ℓ e f) :=
  ⟨h.choose⟩

/-- Non-instance: `0` is of no type (it is not a block).
Catalogue: rt-def-isotypie. -/
theorem not_sameType_zero [Fintype G] [Fintype H] (K : Type*) [Field K] [Algebra O K] (f : O[H]) :
    ¬ SameType π ℓ K (0 : O[G]) f := fun ⟨hyp, _⟩ => BrauerPair.false_of_zero (hyp.pairG ⊥)

/-- Similar pairs satisfy hypotheses 4.2.
Catalogue: rt-def-similar-pairs. -/
theorem MonoidAlgebra.IsSimilarBlockPair.nonempty_fusionHypotheses {e : O[G]} {f : O[H]}
    (h : IsSimilarBlockPair π ℓ e f) :
    Nonempty (FusionHypotheses π ℓ e f) :=
  ⟨h.choose⟩

/-- Non-instance: `0` is similar to nothing.
Catalogue: rt-def-similar-pairs. -/
theorem MonoidAlgebra.not_isSimilarBlockPair_zero (f : O[H]) :
    ¬ IsSimilarBlockPair π ℓ (0 : O[G]) f :=
  fun ⟨hyp, _⟩ => BrauerPair.false_of_zero (hyp.pairG ⊥)

/-- Every block of an `ℓ`-group is nilpotent.
Catalogue: rt-def-nilpotent-block. -/
theorem isNilpotentBlock_of_isPGroup (hG : IsPGroup ℓ G) {e : O[G]} (he : IsBlockIdempotent e) :
    IsNilpotentBlock π ℓ e :=
  ⟨he, fun _ g _ => by obtain ⟨n, hn⟩ := hG g; exact ⟨n, hn ▸ Subgroup.one_mem _⟩⟩

/-- Non-instance: `0` is not a nilpotent block.
Catalogue: rt-def-nilpotent-block. -/
theorem not_isNilpotentBlock_zero : ¬ IsNilpotentBlock π ℓ (0 : O[G]) :=
  fun h => h.1.ne_zero rfl

/-- The trivial character lies in `R_K(X, 1)`.
Catalogue: rt-con-canonical-isometry-i-attached-nilpotent-block-local-system. -/
theorem one_mem_blockCharacters_one {K X : Type*} [Field K] [Group X] :
    (1 : X → K) ∈ blockCharacters (1 : K[X]) :=
  AddSubgroup.subset_closure ⟨FDRep.of (Representation.trivial K X K), map_one _,
    funext fun g => by simp [FDRep.character, FDRep.of_ρ']⟩

/-- `χ ∈ R_K(G, e)`: it is the image `I(1)` of `1 ∈ R_K(D₀, 1)`.
Catalogue: rt-con-canonical-isometry-i-attached-nilpotent-block-local-system. -/
theorem NilpotentBlockIsometry.character_mem [Fintype G] {K : Type*} [Field K] [Algebra O K]
    {e : O[G]} {D₀ : Subgroup G} {hyp : FusionHypotheses π ℓ e (1 : O[D₀])}
    (N : NilpotentBlockIsometry π ℓ K hyp) :
    N.χ.character ∈ blockCharacters (mapRingHom G (algebraMap O K) e) := by
  have h1 : (1 : D₀ → K) ∈ blockCharacters (mapRingHom D₀ (algebraMap O K) 1) := by
    rw [_root_.map_one]; exact one_mem_blockCharacters_one
  rw [← N.map_one ⟨1, h1⟩ rfl]
  exact (N.toAddEquiv ⟨1, h1⟩).2

/-- `d_{(u,e_u)}(I η) = 0` when `η(u) = 0`: the decomposition law scales `d(χ)` by `η(u)`.
Catalogue: rt-con-canonical-isometry-i-attached-nilpotent-block-local-system. -/
theorem NilpotentBlockIsometry.decomposition_eq_zero [Fintype G] {K : Type*} [Field K]
    [Algebra O K] {e : O[G]} {D₀ : Subgroup G} {hyp : FusionHypotheses π ℓ e (1 : O[D₀])}
    (N : NilpotentBlockIsometry π ℓ K hyp) (u : hyp.D)
    (η : blockCharacters (mapRingHom D₀ (algebraMap O K) 1)) (h : η.1 (hyp.ι u) = 0) :
    decompositionMap ℓ K (u : G) (hyp.pairG (Subgroup.zpowers u)).block (N.toAddEquiv η) = 0 := by
  rw [N.decomposition u η, h, zero_smul]

/-- Non-instance: `e = 0` carries no nilpotent-block isometry (it has no subpair).
Catalogue: rt-con-canonical-isometry-i-attached-nilpotent-block-local-system. -/
theorem NilpotentBlockIsometry.isEmpty_zero [Fintype G] {K : Type*} [Field K] [Algebra O K]
    {D₀ : Subgroup G} (hyp : FusionHypotheses π ℓ (0 : O[G]) (1 : O[D₀])) :
    IsEmpty (NilpotentBlockIsometry π ℓ K hyp) :=
  ⟨fun _ => BrauerPair.false_of_zero (hyp.pairG ⊥)⟩

/-- `⟨χ, χ⟩_G = ⟨1, 1⟩_{D₀}`: `I` is an isometry with `I(1) = χ`.
Catalogue: rt-con-canonical-isometry-i-attached-nilpotent-block-local-system. -/
theorem NilpotentBlockIsometry.inner_character_self [Fintype G] {K : Type*} [Field K]
    [Algebra O K] {e : O[G]} {D₀ : Subgroup G} {hyp : FusionHypotheses π ℓ e (1 : O[D₀])}
    (N : NilpotentBlockIsometry π ℓ K hyp) :
    classFunctionInner N.χ.character N.χ.character = classFunctionInner (1 : D₀ → K) 1 := by
  have h1 : (1 : D₀ → K) ∈ blockCharacters (mapRingHom D₀ (algebraMap O K) 1) := by
    rw [_root_.map_one]; exact one_mem_blockCharacters_one
  have := N.inner_map_map ⟨1, h1⟩ ⟨1, h1⟩
  rw [N.map_one ⟨1, h1⟩ rfl] at this
  exact this

namespace IsotypyModels

/-- In `𝔽₂[C]`, `C` commutative of exponent `2`, every square is a scalar.
Catalogue: rt-def-subgroup-controlling-fusion-subpairs-block. -/
theorem sq_eq_single_one {C : Type*} [CommGroup C] (hC : ∀ g : C, g * g = 1)
    (f : MonoidAlgebra (ZMod 2) C) : ∃ c : ZMod 2, f * f = single 1 c := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add f g hf hg =>
    obtain ⟨c, hc⟩ := hf
    obtain ⟨d, hd⟩ := hg
    refine ⟨c + d, ?_⟩
    have h2 : (2 : MonoidAlgebra (ZMod 2) C) = 0 := by
      calc (2 : MonoidAlgebra (ZMod 2) C) = 1 + 1 := one_add_one_eq_two.symm
        _ = single 1 (1 + 1) := by rw [one_def, single_add]
        _ = 0 := by rw [show (1 + 1 : ZMod 2) = 0 from rfl]; exact single_zero _
    have : (f + g) * (f + g) = f * f + g * g + 2 * (f * g) := by ring
    rw [this, h2, zero_mul, add_zero, hc, hd, single_add]
  | single g a => exact ⟨a * a, by rw [single_mul_single, hC]⟩

/-- `1` is a block of `𝔽₂[C]`, `C` commutative of exponent `2`.
Catalogue: rt-def-subgroup-controlling-fusion-subpairs-block. -/
theorem isBlockIdempotent_one {C : Type*} [CommGroup C] (hC : ∀ g : C, g * g = 1) :
    IsBlockIdempotent (1 : MonoidAlgebra (ZMod 2) C) where
  isIdempotentElem := IsIdempotentElem.one
  isMulCentral := Set.mem_center_iff.1 (Set.one_mem_center)
  ne_zero := one_ne_zero
  eq_zero_or_eq f hf _ _ := by
    obtain ⟨c, hc⟩ := sq_eq_single_one hC f
    rw [hf.eq] at hc
    have hcc : c * c = c := by
      have := congrArg (fun x : MonoidAlgebra (ZMod 2) C => x * x) hc
      simp only [hf.eq, single_mul_single, mul_one] at this
      rw [hc] at this
      exact (single_right_injective this).symm
    rw [hc]
    fin_cases c
    · left; exact single_zero _
    · right; rfl

section Exponent2
variable {C : Type*} [CommGroup C] (hb : IsBlockIdempotent (1 : MonoidAlgebra (ZMod 2) C))

local notation "ρ" => blockRep hb.isMulCentral

/-- The diagonal `δ(C) ≤ C × C`.
Catalogue: rt-def-standing-fusion-hypotheses-pair-blocks-common-defect-group. -/
abbrev diag (C : Type*) [CommGroup C] : Subgroup (C × C) :=
  (⊤ : Subgroup C).map ((MonoidHom.id C).prod (MonoidHom.id C))

/-- Membership in the diagonal.
Catalogue: rt-def-standing-fusion-hypotheses-pair-blocks-common-defect-group. -/
theorem mem_diag {p : C × C} : p ∈ diag C ↔ p.1 = p.2 := by
  constructor
  · rintro ⟨g, -, rfl⟩; rfl
  · intro h; exact ⟨p.1, trivial, Prod.ext rfl h⟩

/-- `(a, b)` acts on `𝔽₂C` (commutative) as multiplication by `a b⁻¹`.
Catalogue: rt-def-standing-fusion-hypotheses-pair-blocks-common-defect-group. -/
theorem blockRep_val (p : C × C)
    (x : LinearMap.range (LinearMap.mulLeft (ZMod 2) (1 : MonoidAlgebra (ZMod 2) C))) :
    (ρ p x).1 = of (ZMod 2) C (p.1 * p.2⁻¹) * x.1 := by
  change of (ZMod 2) C p.1 * (x.1 * of (ZMod 2) C p.2⁻¹) = _
  rw [mul_comm x.1, ← mul_assoc, ← map_mul]

/-- `ρ(a, b)` depends only on `a b⁻¹`.
Catalogue: rt-def-standing-fusion-hypotheses-pair-blocks-common-defect-group. -/
theorem blockRep_eq {p p' : C × C} (h : p.1 * p.2⁻¹ = p'.1 * p'.2⁻¹) : ρ p = ρ p' := by
  ext x; rw [blockRep_val hb, blockRep_val hb, h]

/-- `ρ` is constant on `δ`-cosets.
Catalogue: rt-def-standing-fusion-hypotheses-pair-blocks-common-defect-group. -/
theorem blockRep_eq_of_mem {p p' : C × C} (h : p⁻¹ * p' ∈ diag C) : ρ p = ρ p' := by
  apply blockRep_eq hb
  rw [mem_diag] at h
  have hp : p' = p * (p⁻¹ * p') := by group
  rw [hp, Prod.fst_mul, Prod.snd_mul, h]
  group

/-- `κ(a, b) = a b⁻¹`: `ρ(a, b)` is multiplication by `κ(a, b)`.
Catalogue: rt-def-standing-fusion-hypotheses-pair-blocks-common-defect-group. -/
def kappa (C : Type*) [CommGroup C] : C × C →* C := MonoidHom.fst C C * (MonoidHom.snd C C)⁻¹

/-- `κ(a, b) = a b⁻¹`.
Catalogue: rt-def-standing-fusion-hypotheses-pair-blocks-common-defect-group. -/
theorem kappa_apply (p : C × C) : kappa C p = p.1 * p.2⁻¹ := rfl

/-- `κ` kills the diagonal.
Catalogue: rt-def-standing-fusion-hypotheses-pair-blocks-common-defect-group. -/
theorem kappa_eq_one {d : C × C} (hd : d ∈ diag C) : kappa C d = 1 := by
  rw [kappa_apply, (mem_diag.1 hd), mul_inv_cancel]

/-- `ρ` factors through `κ`.
Catalogue: rt-def-standing-fusion-hypotheses-pair-blocks-common-defect-group. -/
theorem blockRep_eq_of_kappa {p p' : C × C} (h : kappa C p = kappa C p') : ρ p = ρ p' :=
  blockRep_eq hb h

/-- A non-trivial group algebra is not relatively projective w.r.t. a proper subgroup of `δ`.
Catalogue: rt-def-standing-fusion-hypotheses-pair-blocks-common-defect-group. -/
theorem not_isRelativelyProjective {H : Subgroup (C × C)} [Finite C] (hH : H ≤ diag C)
    {d : C × C} (hd : d ∈ diag C) (hdH : d ∉ H) (hC : ∀ g : C, g * g = 1) :
    ¬ (ρ).IsRelativelyProjective H := by
  classical
  rintro ⟨φ, -, hφ⟩
  have : Fintype ((C × C) ⧸ H) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype] at hφ
  set F : (C × C) ⧸ H → _ := fun q => ρ (Quotient.out q) ∘ₗ φ ∘ₗ ρ (Quotient.out q)⁻¹
  have hF : ∀ q, F (q * (d : (C × C) ⧸ H)) = F q := by
    intro q
    have hq : (Quotient.out q * d)⁻¹ * Quotient.out (q * (d : (C × C) ⧸ H)) ∈ H := by
      rw [← QuotientGroup.eq]
      simp
    have hk : kappa C (Quotient.out (q * (d : (C × C) ⧸ H))) = kappa C (Quotient.out q) := by
      have := kappa_eq_one (hH hq)
      rw [map_mul, map_inv, map_mul, kappa_eq_one hd, mul_one, inv_mul_eq_one] at this
      exact this.symm
    simp only [F]
    rw [blockRep_eq_of_kappa hb hk, blockRep_eq_of_kappa hb
      (p := (Quotient.out (q * (d : (C × C) ⧸ H)))⁻¹) (p' := (Quotient.out q)⁻¹)
      (by rw [map_inv, map_inv, hk])]
  have hdd : (d : (C × C) ⧸ H) * d = 1 := by
    rw [← QuotientGroup.mk_mul]
    rw [mem_diag] at hd
    have : d * d = 1 := Prod.ext (hC _) (hC _)
    rw [this]; rfl
  have hsum : ∑ q, F q = 0 := by
    refine Finset.sum_involution (fun q _ => q * d) (fun q _ => ?_) (fun q _ _ => ?_)
      (fun q _ => Finset.mem_univ _) (fun q _ => by rw [mul_assoc, hdd, mul_one])
    · rw [hF, ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl, zero_smul]
    · intro h
      apply hdH
      have : (d : (C × C) ⧸ H) = 1 := by simpa using h
      rwa [QuotientGroup.eq_one_iff] at this
  have hne : (⟨1, 1, one_mul _⟩ :
      LinearMap.range (LinearMap.mulLeft (ZMod 2) (1 : MonoidAlgebra (ZMod 2) C))) ≠ 0 := by
    intro h; exact hb.ne_zero (congrArg Subtype.val h)
  apply hne
  have := congrArg (fun f => f ⟨1, 1, one_mul _⟩) hφ
  simp only [F] at hsum
  rw [hsum] at this
  exact this.symm

/-- The projection `x ↦ x(1)·1` on the block `1·𝔽₂C`.
Catalogue: rt-def-standing-fusion-hypotheses-pair-blocks-common-defect-group. -/
noncomputable def coeffOne (C : Type*) [CommGroup C] : Module.End (ZMod 2)
    (LinearMap.range (LinearMap.mulLeft (ZMod 2) (1 : MonoidAlgebra (ZMod 2) C))) where
  toFun x := ⟨single 1 (x.1.coeff 1), single 1 (x.1.coeff 1), one_mul _⟩
  map_add' x y := Subtype.ext (by simp [single_add])
  map_smul' r x := Subtype.ext (by simp)

/-- The kernel of `κ` is the diagonal.
Catalogue: rt-def-standing-fusion-hypotheses-pair-blocks-common-defect-group. -/
theorem mem_diag_of_kappa {p : C × C} (h : kappa C p = 1) : p ∈ diag C :=
  mem_diag.2 (mul_inv_eq_one.1 h)

/-- `𝔽₂C` is relatively `δ(C)`-projective (Higman, `φ = coeffOne`).
Catalogue: rt-def-standing-fusion-hypotheses-pair-blocks-common-defect-group. -/
theorem isRelativelyProjective_diag [Fintype C] : (ρ).IsRelativelyProjective (diag C) := by
  classical
  refine ⟨coeffOne C, fun h hh => ?_, ?_⟩
  · rw [blockRep_eq_of_kappa hb (p' := 1) (by rw [kappa_eq_one hh, map_one]), map_one]
    rfl
  set β : (C × C) ⧸ diag C → C := fun q => kappa C (Quotient.out q)
  have hβ : ∀ q, kappa C (β q, 1) = kappa C (Quotient.out q) := fun q => by
    simp [β, kappa_apply]
  have hinj : Function.Injective β := by
    intro q q' h
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq]
    apply mem_diag_of_kappa
    rw [map_mul, map_inv]
    exact inv_mul_eq_one.2 h
  have hsurj : Function.Surjective β := by
    intro g
    refine ⟨((g, 1) : C × C), ?_⟩
    have h := QuotientGroup.eq.1 (QuotientGroup.out_eq' (((g, 1) : C × C) : (C × C) ⧸ diag C))
    have := kappa_eq_one h
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    simp only [β]
    rw [this, kappa_apply]; simp
  have hF : ∀ q : (C × C) ⧸ diag C, ρ (Quotient.out q) ∘ₗ coeffOne C ∘ₗ ρ (Quotient.out q)⁻¹ =
      (fun g : C => ρ (g, 1) ∘ₗ coeffOne C ∘ₗ ρ (g, 1)⁻¹) (β q) := by
    intro q
    simp only
    rw [blockRep_eq_of_kappa hb (hβ q).symm, blockRep_eq_of_kappa hb (p := (Quotient.out q)⁻¹)
      (p' := (β q, 1)⁻¹) (by rw [map_inv, map_inv, hβ])]
  simp only [hF]
  have key := finsum_comp_equiv (Equiv.ofBijective β ⟨hinj, hsurj⟩) (f := fun g : C =>
    ρ (g, 1) ∘ₗ coeffOne C ∘ₗ ρ (g, 1)⁻¹)
  refine Eq.trans key ?_
  rw [finsum_eq_sum_of_fintype]
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [LinearMap.sum_apply, Submodule.coe_sum]
  have hx : ∀ g : C, ((ρ (g, 1) ∘ₗ coeffOne C ∘ₗ ρ (g, 1)⁻¹) x).1 = single g (x.1.coeff g) := by
    intro g
    rw [LinearMap.comp_apply, blockRep_val hb]
    change of (ZMod 2) C _ * single 1 ((ρ (g, 1)⁻¹ x).1.coeff 1) = _
    rw [blockRep_val hb]
    simp [of_apply, single_mul_single]
  simp only [hx, LinearMap.id_apply]
  conv_rhs => rw [← sum_coeff_single x.1]
  rw [Finsupp.sum_fintype _ _ (fun _ => single_zero _)]

/-- `δ(C)` is a vertex of the block `𝔽₂C` (`C` finite, exponent `2`).
Catalogue: rt-def-standing-fusion-hypotheses-pair-blocks-common-defect-group. -/
theorem isVertex_diag [Fintype C] (hC : ∀ g : C, g * g = 1) : (ρ).IsVertex (diag C) := by
  refine ⟨isRelativelyProjective_diag hb, fun H hH hrp => ?_⟩
  by_contra hne
  obtain ⟨d, hd, hdH⟩ := SetLike.not_le_iff_exists.1 fun h => hne (le_antisymm hH h)
  exact not_isRelativelyProjective hb hH hd hdH hC hrp

end Exponent2

/-- The Brauer map fixes `1` for the centralizer.
Catalogue: rt-def-subgroup-controlling-fusion-subpairs-block. -/
theorem brauerMap_one_centralizer {R G : Type*} [CommRing R] [Group G] (P : Subgroup G) :
    brauerMap P (Subgroup.centralizer (P : Set G)) (1 : MonoidAlgebra R G) = 1 := by
  ext j
  simp only [brauerMap, one_def, coeff_ofCoeff, Finsupp.filter_apply, Finsupp.comapDomain_apply,
    coeff_single]
  rw [if_pos j.2, Finsupp.single_apply, Finsupp.single_apply]
  simp [Subtype.ext_iff]

section Self
variable {C : Type*} [CommGroup C] [Fintype C] (hC : ∀ g : C, g * g = 1)
include hC

omit [Fintype C] in
/-- Subgroups inherit exponent `2`.
Catalogue: rt-def-subgroup-controlling-fusion-subpairs-block. -/
theorem mul_self_sub {S : Subgroup C} (g : S) : g * g = 1 := Subtype.ext (hC g.1)

omit [Fintype C] in
/-- The subpair `(S, 1)` of the principal block of `𝔽₂C`.
Catalogue: rt-def-subgroup-controlling-fusion-subpairs-block. -/
noncomputable def pairC (S : Subgroup C) :
    BrauerPair (RingHom.id (ZMod 2)) 2 (1 : (ZMod 2)[C]) where
  P := S
  block := 1
  isPGroup := IsPGroup.to_subgroup (fun g => ⟨1, by rw [pow_one, pow_two, hC]⟩) S
  isBlockIdempotent := isBlockIdempotent_one (mul_self_sub hC (S := _))
  brauer_mul := by simp [brauerMap_one_centralizer]
  ne_zero := by simp

omit [Fintype C] in
/-- `(S, 1) ⊴ (T, 1)` for `S ≤ T`.
Catalogue: rt-def-subgroup-controlling-fusion-subpairs-block. -/
theorem pairC_le (S T : Subgroup C) (h : S ≤ T) : pairC hC S ≤ pairC hC T := by
  refine Relation.ReflTransGen.single ⟨h, inferInstance, fun u _ => ?_, ?_⟩
  · rw [mul_comm (of (ZMod 2) C u), mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  · have h1 : mapDomain Subtype.val (1 : (ZMod 2)[Subgroup.centralizer (S : Set C)]) =
        (1 : (ZMod 2)[C]) := by rw [one_def, one_def, mapDomain_single]; rfl
    change brauerMap T (Subgroup.centralizer (T : Set C)) (mapRingHom C (RingHom.id (ZMod 2))
      (mapDomain Subtype.val (1 : (ZMod 2)[Subgroup.centralizer (S : Set C)]))) *
        mapRingHom _ (RingHom.id (ZMod 2)) (1 : (ZMod 2)[Subgroup.centralizer (T : Set C)]) =
      mapRingHom _ (RingHom.id (ZMod 2)) (1 : (ZMod 2)[Subgroup.centralizer (T : Set C)])
    rw [h1, map_one, map_one, brauerMap_one_centralizer, one_mul]

/-- Hypotheses 4.2 for the principal block of `𝔽₂C` against itself, `D = C`.
Catalogue: rt-def-standing-fusion-hypotheses-pair-blocks-common-defect-group. -/
noncomputable def hypSelf : FusionHypotheses (RingHom.id (ZMod 2)) 2 (1 : (ZMod 2)[C])
    (1 : (ZMod 2)[C]) where
  D := ⊤
  ι := (⊤ : Subgroup C).subtype
  injective := Subtype.val_injective
  isBlockG := isBlockIdempotent_one hC
  isBlockH := isBlockIdempotent_one hC
  isDefectG := isVertex_diag (isBlockIdempotent_one hC) hC
  isDefectH := by rw [Subgroup.range_subtype]; exact isVertex_diag (isBlockIdempotent_one hC) hC
  pairG P := pairC hC (P.map (⊤ : Subgroup C).subtype)
  pairH P := pairC hC (P.map (⊤ : Subgroup C).subtype)
  pairG_P _ := rfl
  pairH_P _ := rfl
  pairG_le P := pairC_le hC _ _ (Subgroup.map_mono le_top)
  pairH_le P := pairC_le hC _ _ (Subgroup.map_mono le_top)
  fusionMaps_eq _ _ := rfl

end Self

/-- `1` is a source idempotent of the principal block of `𝔽₂C` for `(P, 1)`.
Catalogue: rt-def-fusion-compatible-equivalence. -/
theorem sourceOne {C : Type*} [CommGroup C] (hC : ∀ g : C, g * g = 1) (P : Subgroup C) :
    IsSourceIdempotent (RingHom.id (ZMod 2)) (1 : (ZMod 2)[C]) P
      (mapRingHom _ (RingHom.id (ZMod 2)) 1) 1 where
  mul_block := one_mul _
  fixed _ _ := by rw [mul_one, one_mul]
  isIdempotentElem := IsIdempotentElem.one
  ne_zero := one_ne_zero
  primitive j _ _ hj _ _ := (isBlockIdempotent_one hC).eq_zero_or_eq j hj
    (Set.mem_center_iff.1 (Semigroup.mem_center_iff.2 fun _ => mul_comm _ _)) (mul_one j)
  brauer_ne_zero := by rw [map_one, brauerMap_one_centralizer]; exact one_ne_zero
  brauer_mul := by rw [map_one, map_one, mul_one]

/-- `C₂` has exponent `2`.
Catalogue: rt-def-subgroup-controlling-fusion-subpairs-block. -/
theorem mul_self_C2 (g : C₂) : g * g = 1 := by
  revert g; decide

/-- The subpair `(C₂, 1)` of the principal `2`-block of `C₂` (`O = k = 𝔽₂`, `π = id`, `ℓ = 2`).
Catalogue: rt-def-subgroup-controlling-fusion-subpairs-block. -/
noncomputable def principalPairC2 : BrauerPair (RingHom.id (ZMod 2)) 2 (1 : (ZMod 2)[C₂]) :=
  pairC mul_self_C2 ⊤

/-- The Brauer element `(t, 1)` of the principal `2`-block of `C₂`, `⟨t⟩ = C₂` (`O = k = 𝔽₂`).
Catalogue: rt-def-generalized-decomposition-map. -/
noncomputable def principalElementC2 :
    BrauerElement (RingHom.id (ZMod 2)) 2 (1 : (ZMod 2)[C₂]) :=
  { principalPairC2 with
    x := t₂
    P_eq := by
      refine (eq_top_iff.2 fun g _ => ?_).symm
      have : ∀ g : C₂, g = 1 ∨ g = t₂ := by decide
      rcases this g with rfl | rfl
      · exact one_mem _
      · exact Subgroup.mem_zpowers _ }

/-- Hypotheses 4.2 for the principal `2`-block of `C₂` against itself, defect group `C₂` (proved
via Higman's criterion, `isVertex_diag`), `O = k = 𝔽₂`.
Catalogue: rt-def-standing-fusion-hypotheses-pair-blocks-common-defect-group. -/
noncomputable def hypC2 : FusionHypotheses (RingHom.id (ZMod 2)) 2 (1 : (ZMod 2)[C₂])
    (1 : (ZMod 2)[C₂]) :=
  hypSelf mul_self_C2

/-- Degenerate: the zero map with the zero local system, for `hypC2`.
Catalogue: rt-def-fusion-compatible-linear-map-local-system. -/
noncomputable def localSystemZeroC2 : hypC2.LocalSystem (ZMod 2) 0 :=
  ⟨fun _ _ => 0, fun _ _ _ _ _ _ => by simp⟩

/-- `(ι × ι)(D) = δ(C)` for `D = C`.
Catalogue: rt-def-fusion-compatible-equivalence. -/
theorem range_prod_subtype {C : Type*} [CommGroup C] :
    ((⊤ : Subgroup C).subtype.prod (⊤ : Subgroup C).subtype).range = diag C := by
  ext p
  rw [mem_diag]
  constructor
  · rintro ⟨d, rfl⟩; rfl
  · intro h; exact ⟨⟨p.1, trivial⟩, Prod.ext rfl h⟩

section Link
variable {R : Type*} [CommRing R] {C : Type*} [CommGroup C] (hb : IsBlockIdempotent (1 : R[C]))

/-- `y ∈ RC` acts on the left of the block `1·RC` by left multiplication.
Catalogue: rt-def-fusion-compatible-equivalence. -/
theorem blockRep_inl_apply (y : R[C]) (m : LinearMap.range (LinearMap.mulLeft R (1 : R[C]))) :
    (Representation.asAlgebraHom ((blockRep hb.isMulCentral).comp (MonoidHom.inl C C)) y m).1 =
      y * m.1 := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, LinearMap.add_apply, Submodule.coe_add, hy, hz, add_mul]
  | single g a =>
    rw [Representation.asAlgebraHom_single, LinearMap.smul_apply, Submodule.coe_smul]
    change a • (of R C g * (m.1 * of R C (1 : C)⁻¹)) = _
    rw [inv_one, map_one, mul_one, ← smul_mul_assoc, of_apply, smul_single', mul_one]

/-- `y ∈ RC` acts on the right of the block `1·RC` (`m · h = ρ(1, h⁻¹) m`) by right
multiplication.
Catalogue: rt-def-fusion-compatible-equivalence. -/
theorem blockRep_right_apply (y : R[C]) (m : LinearMap.range (LinearMap.mulLeft R (1 : R[C]))) :
    ((y.coeff.sum fun h a => a • blockRep hb.isMulCentral (1, h⁻¹)) m).1 = m.1 * y := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz =>
    rw [coeff_add, Finsupp.sum_add_index' (h := fun h a => a • blockRep hb.isMulCentral (1, h⁻¹))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _), LinearMap.add_apply,
      Submodule.coe_add, hy, hz, mul_add]
  | single g a =>
    rw [coeff_single, Finsupp.sum_single_index (h := fun h a => a • blockRep hb.isMulCentral
      (1, h⁻¹)) (zero_smul _ _), LinearMap.smul_apply, Submodule.coe_smul]
    change a • (of R C 1 * (m.1 * of R C g⁻¹⁻¹)) = _
    rw [inv_inv, map_one, one_mul, ← mul_smul_comm, of_apply, smul_single', mul_one]

/-- `1` acts on the right of the block `1·RC` as the identity.
Catalogue: rt-def-fusion-compatible-equivalence. -/
theorem blockRep_right_one :
    (1 : R[C]).coeff.sum (fun h a => a • blockRep hb.isMulCentral (1, h⁻¹)) = 1 := by
  have h1 : (1 : R[C]).coeff = Finsupp.single 1 1 := by rw [← coeff_single, ← one_def]
  rw [h1, Finsupp.sum_single_index (h := fun h a => a • blockRep hb.isMulCentral (1, h⁻¹))
    (zero_smul _ _), inv_one, one_smul]
  exact map_one _

end Link

section Puig
variable {R : Type*} [CommRing R]

/-- The twist `x ↦ χ(x) ρ(x)` of a representation by a character `χ`.
Catalogue: rt-def-fusion-compatible-equivalence. -/
def twistRep {X M : Type*} [Group X] [AddCommGroup M] [Module R M] (χ : X →* R)
    (ρ : Representation R X M) : Representation R X M where
  toFun x := χ x • ρ x
  map_one' := by rw [map_one, map_one, one_smul]
  map_mul' x y := by rw [map_mul, map_mul, smul_mul_smul_comm]

/-- The character `x ↦ χ(x⁻¹)`.
Catalogue: rt-def-fusion-compatible-equivalence. -/
def invChar {X : Type*} [Group X] (χ : X →* R) : X →* R where
  toFun x := χ x⁻¹
  map_one' := by rw [inv_one, map_one]
  map_mul' x y := by rw [mul_inv_rev, map_mul, mul_comm]

section Twist
variable {X M : Type*} [Group X] [AddCommGroup M] [Module R M]

/-- Twisting by `χ` and then by `x ↦ χ(x⁻¹)` gives back `ρ`.
Catalogue: rt-def-fusion-compatible-equivalence. -/
theorem twistRep_invChar (χ : X →* R) (ρ : Representation R X M) :
    twistRep (invChar χ) (twistRep χ ρ) = ρ := by
  ext x : 1
  change χ x⁻¹ • χ x • ρ x = ρ x
  rw [smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]

/-- Relative projectivity survives a twist by a character.
Catalogue: rt-def-fusion-compatible-equivalence. -/
theorem isRelativelyProjective_twistRep (χ : X →* R) {ρ : Representation R X M}
    {H : Subgroup X} (h : ρ.IsRelativelyProjective H) :
    (twistRep χ ρ).IsRelativelyProjective H := by
  obtain ⟨φ, hc, hs⟩ := h
  refine ⟨φ, fun x hx => ?_, ?_⟩
  · change (χ x • ρ x) ∘ₗ φ = φ ∘ₗ (χ x • ρ x)
    rw [LinearMap.smul_comp, LinearMap.comp_smul, hc x hx]
  · rw [← hs]
    congr 1
    funext q
    change (χ _ • ρ _) ∘ₗ φ ∘ₗ (χ _ • ρ _) = _
    simp only [LinearMap.comp_smul, LinearMap.smul_comp, smul_smul, ← map_mul, inv_mul_cancel,
      map_one, one_smul]

/-- A vertex survives a twist by a character.
Catalogue: rt-def-fusion-compatible-equivalence. -/
theorem isVertex_twistRep (χ : X →* R) {ρ : Representation R X M} {Q : Subgroup X}
    (h : ρ.IsVertex Q) : (twistRep χ ρ).IsVertex Q :=
  ⟨isRelativelyProjective_twistRep χ h.1, fun H hH hp => h.2 H hH
    (twistRep_invChar χ ρ ▸ isRelativelyProjective_twistRep (invChar χ) hp)⟩

/-- Every representation is relatively projective for the whole group.
Catalogue: rt-def-fusion-compatible-equivalence. -/
theorem isRelativelyProjective_top (ρ : Representation R X M) :
    ρ.IsRelativelyProjective ⊤ := by
  refine ⟨LinearMap.id, fun _ _ => by rw [LinearMap.comp_id, LinearMap.id_comp], ?_⟩
  have h1 : ∀ q : X ⧸ (⊤ : Subgroup X), q = 1 := fun q => by
    induction q using QuotientGroup.induction_on with
    | H x => exact (QuotientGroup.eq_one_iff x).2 trivial
  rw [finsum_eq_single _ (1 : X ⧸ (⊤ : Subgroup X)) fun q hq => absurd (h1 q) hq]
  ext m
  change ρ _ (ρ _ m) = m
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

end Twist

/-- The rank-one representation `x ↦ χ(x)` on `R`.
Catalogue: rt-def-fusion-compatible-equivalence. -/
abbrev lineRep {X : Type*} [Group X] (χ : X →* R) : Representation R X R :=
  twistRep χ (Representation.trivial R X R)

/-- A rank-one representation of a finite commutative group is not relatively projective
for a subgroup missing an involution `d`, over a ring mapping to `𝔽₂`.
Catalogue: rt-def-fusion-compatible-equivalence. -/
theorem not_isRelativelyProjective_lineRep {X : Type*} [CommGroup X] [Finite X]
    (ψ : R →+* ZMod 2) (χ : X →* R) {H : Subgroup X} {d : X} (hdH : d ∉ H) (hdd : d * d = 1) :
    ¬ (lineRep χ).IsRelativelyProjective H := by
  classical
  intro h
  have h' := twistRep_invChar χ (Representation.trivial R X R) ▸
    isRelativelyProjective_twistRep (invChar χ) h
  obtain ⟨φ, -, hφ⟩ := h'
  have : Fintype (X ⧸ H) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype] at hφ
  have h1 := congrArg (fun f => ψ (f 1)) hφ
  simp only [LinearMap.sum_apply, map_sum, LinearMap.comp_apply, Representation.trivial_apply,
    LinearMap.id_apply, map_one] at h1
  have hdd' : (d : X ⧸ H) * d = 1 := by rw [← QuotientGroup.mk_mul, hdd]; rfl
  have hsum : ∑ _q : X ⧸ H, ψ (φ 1) = 0 := by
    refine Finset.sum_involution (fun q _ => q * d) (fun q _ => ?_) (fun q _ _ => ?_)
      (fun q _ => Finset.mem_univ _) (fun q _ => by rw [mul_assoc, hdd', mul_one])
    · generalize ψ (φ 1) = a; revert a; decide
    · intro hq
      apply hdH
      have : (d : X ⧸ H) = 1 := by simpa using hq
      rwa [QuotientGroup.eq_one_iff] at this
  rw [hsum] at h1
  exact absurd h1 (by decide)

/-- The whole group is the vertex of a rank-one representation of a finite commutative
group of exponent `2`, over a ring mapping to `𝔽₂`.
Catalogue: rt-def-fusion-compatible-equivalence. -/
theorem isVertex_lineRep {X : Type*} [CommGroup X] [Finite X] (ψ : R →+* ZMod 2) (χ : X →* R)
    (hX : ∀ x : X, x * x = 1) : (lineRep χ).IsVertex ⊤ :=
  ⟨isRelativelyProjective_top _, fun H _ hp => by
    by_contra hne
    obtain ⟨d, -, hdH⟩ := SetLike.not_le_iff_exists.1 fun h => hne (le_antisymm le_top h)
    exact not_isRelativelyProjective_lineRep ψ χ hdH (hX d) hp⟩

/-- A rank-one representation is an endopermutation module (`End_R(R) = R·id`).
Catalogue: rt-def-fusion-compatible-equivalence. -/
theorem isEndopermutation_lineRep {X : Type*} [Group X] (χ : X →* R) :
    (lineRep χ).IsEndopermutation := by
  refine ⟨PUnit, (Module.Basis.singleton PUnit R).map (LinearMap.ringLmapEquivSelf R R R).symm,
    fun g i => ⟨i, LinearMap.ext fun v => ?_⟩⟩
  simp only [Module.End.mul_apply, lineRep, twistRep, MonoidHom.coe_mk, OneHom.coe_mk,
    LinearMap.smul_apply, Representation.trivial_apply, map_smul, smul_smul, ← map_mul,
    inv_mul_cancel, map_one, one_smul]

/-- A rank-one representation over a ring whose only idempotents are `0`, `1` is
indecomposable.
Catalogue: rt-def-fusion-compatible-equivalence. -/
theorem isIndecomposable_lineRep {X : Type*} [Group X] [Nontrivial R]
    (hR : ∀ a : R, a * a = a → a = 0 ∨ a = 1) (χ : X →* R) : (lineRep χ).IsIndecomposable := by
  refine ⟨inferInstance, fun W₁ W₂ h => ?_⟩
  have hsup := congrArg Subrepresentation.toSubmodule h.codisjoint.eq_top
  have hinf := congrArg Subrepresentation.toSubmodule h.disjoint.eq_bot
  change W₁.toSubmodule ⊔ W₂.toSubmodule = ⊤ at hsup
  change W₁.toSubmodule ⊓ W₂.toSubmodule = ⊥ at hinf
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top (x := (1 : R)))
  have h0 : ∀ x, x ∈ W₁.toSubmodule → x ∈ W₂.toSubmodule → x = 0 := fun x h1 h2 =>
    (Submodule.mem_bot R).1 (hinf ▸ Submodule.mem_inf.2 ⟨h1, h2⟩)
  have htop : ∀ W : Subrepresentation (lineRep χ), (1 : R) ∈ W.toSubmodule →
      ∀ y : R, y ∈ W.toSubmodule := fun W h1 y => by
    simpa using W.toSubmodule.smul_mem y h1
  have hab0 : a * b = 0 := h0 _ (by simpa [mul_comm] using W₁.toSubmodule.smul_mem b ha)
    (by simpa using W₂.toSubmodule.smul_mem a hb)
  have ha2 : a * a = a := by linear_combination a * hab - hab0
  rcases hR a ha2 with rfl | rfl
  · left
    rw [zero_add] at hab
    subst hab
    exact Subrepresentation.ext (show W₁.toSubmodule = ⊥ from
      eq_bot_iff.2 fun x hx => (Submodule.mem_bot R).2 (h0 x hx (htop W₂ hb x)))
  · right
    exact Subrepresentation.ext (show W₂.toSubmodule = ⊥ from
      eq_bot_iff.2 fun x hx => (Submodule.mem_bot R).2 (h0 x (htop W₁ ha x) hx))

variable {C : Type*} [CommGroup C] (hb : IsBlockIdempotent (1 : R[C])) (ν : C →* R)

/-- The bimodule `R C` twisted on the right by `ν`: `(a, b) · m = ν(b) a m b⁻¹`.
Catalogue: rt-def-fusion-compatible-equivalence. -/
noncomputable abbrev twistBlockRep :
    Representation R (C × C) (LinearMap.range (LinearMap.mulLeft R (1 : R[C]))) :=
  twistRep (ν.comp (MonoidHom.snd C C)) (blockRep hb.isMulCentral)

/-- `(a, b) · m = ν(b) a m b⁻¹`.
Catalogue: rt-def-fusion-compatible-equivalence. -/
theorem twistBlockRep_val (p : C × C) (m : LinearMap.range (LinearMap.mulLeft R (1 : R[C]))) :
    (twistBlockRep hb ν p m).1 = (ν p.2 • (of R C p.1 * (m.1 * of R C p.2⁻¹)) : R[C]) := rfl

/-- The left action is not twisted.
Catalogue: rt-def-fusion-compatible-equivalence. -/
theorem twistBlockRep_inl : (twistBlockRep hb ν).comp (MonoidHom.inl C C) =
    (blockRep hb.isMulCentral).comp (MonoidHom.inl C C) := by
  ext g : 1
  simp only [MonoidHom.comp_apply, MonoidHom.inl_apply, twistRep, MonoidHom.coe_mk,
    OneHom.coe_mk, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_snd, map_one,
    one_smul]

/-- The twisted bimodule `R C` is indecomposable (`1` is a block).
Catalogue: rt-def-fusion-compatible-equivalence. -/
theorem isIndecomposable_twistBlockRep : (twistBlockRep hb ν).IsIndecomposable := by
  set B := LinearMap.range (LinearMap.mulLeft R (1 : R[C]))
  have hone : (1 : R[C]) ∈ B := ⟨1, one_mul 1⟩
  refine ⟨⟨⟨⟨1, hone⟩, 0, fun h => hb.ne_zero (congrArg Subtype.val h)⟩⟩, fun W₁ W₂ h => ?_⟩
  have hmul : ∀ W : Subrepresentation (twistBlockRep hb ν), ∀ x ∈ W.toSubmodule, ∀ y : R[C],
      (⟨y * x.1, y * x.1, one_mul _⟩ : B) ∈ W.toSubmodule := by
    intro W x hx y
    induction y using MonoidAlgebra.induction_linear with
    | zero => convert W.toSubmodule.zero_mem using 1; exact Subtype.ext (zero_mul _)
    | add y z hy hz =>
      convert W.toSubmodule.add_mem hy hz using 1; exact Subtype.ext (add_mul _ _ _)
    | single g c =>
      convert W.toSubmodule.smul_mem c (W.apply_mem_toSubmodule (g, 1) hx) using 1
      refine Subtype.ext ?_
      rw [Submodule.coe_smul, twistBlockRep_val]
      simp only [map_one, one_smul, inv_one, mul_one]
      rw [← smul_mul_assoc, of_apply, smul_single', mul_one]
  have hsup := congrArg Subrepresentation.toSubmodule h.codisjoint.eq_top
  have hinf := congrArg Subrepresentation.toSubmodule h.disjoint.eq_bot
  change W₁.toSubmodule ⊔ W₂.toSubmodule = ⊤ at hsup
  change W₁.toSubmodule ⊓ W₂.toSubmodule = ⊥ at hinf
  obtain ⟨a, ha, b, hb', hab⟩ :=
    Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top (x := (⟨1, hone⟩ : B)))
  have h0 : ∀ x, x ∈ W₁.toSubmodule → x ∈ W₂.toSubmodule → x = 0 := fun x h1 h2 =>
    (Submodule.mem_bot R).1 (hinf ▸ Submodule.mem_inf.2 ⟨h1, h2⟩)
  have htop : ∀ W : Subrepresentation (twistBlockRep hb ν), (⟨1, hone⟩ : B) ∈ W.toSubmodule →
      ∀ y : B, y ∈ W.toSubmodule := fun W h1 y => by
    convert hmul W _ h1 y.1 using 1; exact Subtype.ext (mul_one _).symm
  have hab' : a.1 + b.1 = 1 := congrArg Subtype.val hab
  have hab0 : a.1 * b.1 = 0 := congrArg Subtype.val (h0 ⟨a.1 * b.1, a.1 * b.1, one_mul _⟩
    (by convert hmul W₁ a ha b.1 using 1; exact Subtype.ext (mul_comm _ _)) (hmul W₂ b hb' a.1))
  have ha2 : IsIdempotentElem a.1 := by
    change a.1 * a.1 = a.1; linear_combination a.1 * hab' - hab0
  rcases hb.eq_zero_or_eq a.1 ha2
    (Set.mem_center_iff.1 (Semigroup.mem_center_iff.2 fun _ => mul_comm _ _)) (mul_one _)
    with h | h
  · left
    have hb1 : b = ⟨1, hone⟩ := Subtype.ext (show b.1 = 1 by rw [← hab', h, zero_add])
    exact Subrepresentation.ext (show W₁.toSubmodule = ⊥ from eq_bot_iff.2 fun x hx =>
      (Submodule.mem_bot R).2 (h0 x hx (htop W₂ (hb1 ▸ hb') x)))
  · right
    have ha1 : a = ⟨1, hone⟩ := Subtype.ext h
    exact Subrepresentation.ext (show W₂.toSubmodule = ⊥ from eq_bot_iff.2 fun x hx =>
      (Submodule.mem_bot R).2 (h0 x (htop W₁ (ha1 ▸ ha) x) hx))

/-- `ν(g⁻¹) = ν(g)` for a character of order `2`.
Catalogue: rt-def-fusion-compatible-equivalence. -/
theorem nu_inv (hν : ∀ g, ν g * ν g = 1) (g : C) : ν g⁻¹ = ν g := by
  have h := congrArg (· * ν g⁻¹) (hν g)
  simp only [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one, one_mul] at h
  exact h.symm

/-- The algebra map `Σ c_g g ↦ Σ c_g ν(g) g` of `R C`.
Catalogue: rt-def-fusion-compatible-equivalence. -/
noncomputable def twistAlg : R[C] →ₐ[R] R[C] :=
  MonoidAlgebra.lift R R[C] C
    { toFun g := single g (ν g)
      map_one' := by rw [map_one, ← one_def]
      map_mul' g h := by rw [single_mul_single, map_mul] }

/-- `twistAlg` on `c g`.
Catalogue: rt-def-fusion-compatible-equivalence. -/
theorem twistAlg_single (g : C) (c : R) : twistAlg ν (single g c) = single g (c * ν g) := by
  rw [twistAlg, MonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk, smul_single']

/-- `twistAlg` is an involution when `ν² = 1`.
Catalogue: rt-def-fusion-compatible-equivalence. -/
theorem twistAlg_twistAlg (hν : ∀ g, ν g * ν g = 1) (x : R[C]) :
    twistAlg ν (twistAlg ν x) = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single g c => rw [twistAlg_single, twistAlg_single, mul_assoc, hν, mul_one]

/-- The ring automorphism of the corner `1·R C·1 = R C` induced by `twistAlg`.
Catalogue: rt-def-fusion-compatible-equivalence. -/
noncomputable def cornerTwist : hb.isIdempotentElem.Corner →+* hb.isIdempotentElem.Corner where
  toFun c := ⟨twistAlg ν c.1,
    (Subsemigroup.mem_corner_iff hb.isIdempotentElem).2 ⟨one_mul _, mul_one _⟩⟩
  map_one' := Subtype.ext (show twistAlg ν 1 = 1 from map_one _)
  map_mul' x y := Subtype.ext (show twistAlg ν (x.1 * y.1) = _ from map_mul _ _ _)
  map_zero' := Subtype.ext (show twistAlg ν 0 = 0 from map_zero _)
  map_add' x y := Subtype.ext (show twistAlg ν (x.1 + y.1) = _ from map_add _ _ _)

/-- `cornerTwist` is an involution.
Catalogue: rt-def-fusion-compatible-equivalence. -/
theorem cornerTwist_comp (hν : ∀ g, ν g * ν g = 1) :
    (cornerTwist hb ν).comp (cornerTwist hb ν) = RingHom.id _ :=
  RingHom.ext fun c => Subtype.ext (twistAlg_twistAlg ν hν c.1)

/-- The equivalence `V ↦ V ⊗ ν` of `R C`-modules: restriction of scalars along `cornerTwist`.
Catalogue: rt-def-fusion-compatible-equivalence. -/
noncomputable def twistEquiv (hν : ∀ g, ν g * ν g = 1) :
    ModuleCat.{v} hb.isIdempotentElem.Corner ≌ ModuleCat.{v} hb.isIdempotentElem.Corner :=
  CategoryTheory.Equivalence.mk (ModuleCat.restrictScalars (cornerTwist hb ν))
    (ModuleCat.restrictScalars (cornerTwist hb ν))
    ((ModuleCat.restrictScalarsId' _ (cornerTwist_comp hb ν hν)).symm ≪≫
      ModuleCat.restrictScalarsComp' _ _ _ rfl)
    ((ModuleCat.restrictScalarsComp' _ _ _ rfl).symm ≪≫
      ModuleCat.restrictScalarsId' _ (cornerTwist_comp hb ν hν))

/-- `y ∈ R C` acts on the right of the twisted bimodule (`m · h = (1, h⁻¹) · m`) as right
multiplication by `twistAlg y`.
Catalogue: rt-def-fusion-compatible-equivalence. -/
theorem twistBlockRep_right_apply (hν : ∀ g, ν g * ν g = 1) (y : R[C])
    (m : LinearMap.range (LinearMap.mulLeft R (1 : R[C]))) :
    ((y.coeff.sum fun h a => a • twistBlockRep hb ν (1, h⁻¹)) m).1 = m.1 * twistAlg ν y := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz =>
    rw [coeff_add, Finsupp.sum_add_index' (h := fun h a => a • twistBlockRep hb ν (1, h⁻¹))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _), LinearMap.add_apply,
      Submodule.coe_add, hy, hz, map_add, mul_add]
  | single g a =>
    rw [coeff_single, Finsupp.sum_single_index (h := fun h a => a • twistBlockRep hb ν (1, h⁻¹))
      (zero_smul _ _), LinearMap.smul_apply, Submodule.coe_smul, twistBlockRep_val,
      twistAlg_single]
    simp only [nu_inv ν hν, inv_inv, map_one, one_mul, of_apply]
    rw [smul_smul, ← mul_smul_comm, smul_single', mul_one]

/-- `1` acts on the right of the twisted bimodule as the identity.
Catalogue: rt-def-fusion-compatible-equivalence. -/
theorem twistBlockRep_right_one :
    (1 : R[C]).coeff.sum (fun h a => a • twistBlockRep hb ν (1, h⁻¹)) = 1 := by
  have h1 : (1 : R[C]).coeff = Finsupp.single 1 1 := by rw [← coeff_single, ← one_def]
  rw [h1, Finsupp.sum_single_index (h := fun h a => a • twistBlockRep hb ν (1, h⁻¹))
    (zero_smul _ _), inv_one, one_smul]
  exact map_one _

/-- `Ind_{ΔC}^{C × C}(ν)` absorbs `(d, d)` into the scalar `ν(d)`.
Catalogue: rt-def-fusion-compatible-equivalence. -/
theorem indMk_diag (p : C × C) (d : C) :
    Representation.IndV.mk (diag C).subtype (lineRep (ν.comp ((MonoidHom.snd C C).comp
      (diag C).subtype))) p 1 =
    ν d • Representation.IndV.mk (diag C).subtype (lineRep (ν.comp ((MonoidHom.snd C C).comp
      (diag C).subtype))) ((d, d) * p) 1 := by
  simp only [Representation.IndV.mk, LinearMap.comp_apply, TensorProduct.mk_apply]
  rw [← Representation.Coinvariants.mk_self_apply _ ⟨(d, d), mem_diag.2 rfl⟩,
    Representation.tprod_apply, TensorProduct.map_tmul]
  simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
    Representation.ofMulAction_single, smul_eq_mul, lineRep, twistRep, MonoidHom.coe_mk,
    OneHom.coe_mk, LinearMap.smul_apply, Representation.trivial_apply, MonoidHom.coe_snd]
  rw [show (ν (d, d).2 * 1 : R) = ν d • (1 : R) by simp, TensorProduct.tmul_smul]
  exact LinearMap.map_smul _ _ _

/-- The twisted bimodule `R C` is a direct summand of `Ind_{ΔC}^{C × C}(ν)`.
Catalogue: rt-def-fusion-compatible-equivalence. -/
theorem isDirectSummand_ind (hν : ∀ g, ν g * ν g = 1) (Q : Subgroup (C × C))
    (hQ : Q = diag C) :
    (twistBlockRep hb ν).IsDirectSummand
      (Representation.ind Q.subtype (lineRep (ν.comp ((MonoidHom.snd C C).comp Q.subtype)))) := by
  subst hQ
  set σ := lineRep (ν.comp ((MonoidHom.snd C C).comp (diag C).subtype))
  set B := LinearMap.range (LinearMap.mulLeft R (1 : R[C]))
  let s₀ : R[C] →ₗ[R] Representation.IndV (diag C).subtype σ :=
    Finsupp.linearCombination R (fun g => Representation.IndV.mk (diag C).subtype σ (g⁻¹, 1) 1) ∘ₗ
      (coeffLinearEquiv R).toLinearMap
  have hs₀ : ∀ g c, s₀ (single g c) = c • Representation.IndV.mk (diag C).subtype σ (g⁻¹, 1) 1 :=
    fun g c => by simp [s₀, coeff_single]
  let elt : C × C → B := fun p => ⟨single (p.1⁻¹ * p.2) (ν p.2), _, one_mul _⟩
  let r₀ : R[C × C] →ₗ[R] B :=
    Finsupp.linearCombination R elt ∘ₗ (coeffLinearEquiv R).toLinearMap
  have hr₀ : ∀ p c, r₀ (single p c) = c • elt p := fun p c => by simp [r₀, coeff_single]
  let r₁ : TensorProduct R R[C × C] R →ₗ[R] B :=
    r₀ ∘ₗ (TensorProduct.rid R R[C × C]).toLinearMap
  have hr₁ : ∀ p c v, r₁ (single p c ⊗ₜ v) = (v * c) • elt p := fun p c v => by
    simp [r₁, hr₀, smul_smul, smul_single']
  have hinv : ∀ q : diag C, r₁ ∘ₗ Representation.tprod
      ((Representation.leftRegular R (C × C)).comp (diag C).subtype) σ q = r₁ := by
    rintro ⟨⟨d, d'⟩, hd⟩
    obtain rfl : d = d' := mem_diag.1 hd
    refine TensorProduct.ext' fun x v => ?_
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add] at hx hy ⊢; rw [hx, hy]
    | single p c =>
      rw [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul]
      simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
        Representation.ofMulAction_single, smul_eq_mul, σ, lineRep, twistRep, MonoidHom.coe_mk,
        OneHom.coe_mk, LinearMap.smul_apply, Representation.trivial_apply, MonoidHom.coe_snd]
      rw [hr₁, hr₁]
      refine Subtype.ext ?_
      simp only [elt, Submodule.coe_smul, smul_single', Prod.fst_mul, Prod.snd_mul, mul_inv_rev,
        mul_assoc, inv_mul_cancel_left, map_mul, smul_eq_mul]
      congr 1
      linear_combination (v * c * ν p.2) * hν d
  let r := Representation.Coinvariants.lift _ r₁ hinv
  have hrmk : ∀ p, r (Representation.IndV.mk (diag C).subtype σ p 1) = elt p := fun p => by
    simp [r, Representation.IndV.mk, hr₁]
  refine ⟨⟨s₀ ∘ₗ B.subtype, ?_⟩, ⟨r, ?_⟩, ?_⟩
  · rintro ⟨a, b⟩
    have key : ∀ x : R[C], s₀ (ν b • (of R C a * (x * of R C b⁻¹))) =
        Representation.ind (diag C).subtype σ (a, b) (s₀ x) := by
      intro x
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [add_mul, mul_add, smul_add, map_add, hx, hy]
      | single g c =>
        have hXY : ((b, b) * ((g⁻¹, 1) * (a, b)⁻¹) : C × C) = ((a * (g * b⁻¹))⁻¹, 1) :=
          Prod.ext (by simp only [Prod.fst_mul, Prod.fst_inv, mul_inv_rev, inv_inv]; ac_rfl)
            (by simp)
        rw [of_apply, of_apply, single_mul_single, single_mul_single, smul_single', hs₀, hs₀,
          map_smul, Representation.ind_mk, indMk_diag ν ((g⁻¹, 1) * (a, b)⁻¹) b, smul_smul, hXY]
        congr 1
        ring
    exact LinearMap.ext fun m => key m.1
  · rintro ⟨a, b⟩
    apply Representation.IndV.hom_ext
    intro h
    apply LinearMap.ext_ring
    change r (Representation.ind _ σ (a, b) (Representation.IndV.mk _ σ h 1)) =
      twistBlockRep hb ν (a, b) (r (Representation.IndV.mk _ σ h 1))
    rw [Representation.ind_mk, hrmk, hrmk]
    refine Subtype.ext ?_
    rw [twistBlockRep_val]
    simp only [elt, of_apply, single_mul_single, smul_single', Prod.fst_mul, Prod.snd_mul,
      Prod.fst_inv, Prod.snd_inv, map_mul, nu_inv ν hν, one_mul, mul_one, MonoidHom.coe_comp,
      Function.comp_apply, MonoidHom.coe_snd]
    congr 1
    all_goals first | ring | simp only [mul_inv_rev, inv_inv, mul_comm, mul_left_comm, mul_assoc]
  · refine Representation.IntertwiningMap.ext (LinearMap.ext fun m => ?_)
    obtain ⟨x, hx⟩ := m
    refine Subtype.ext ?_
    change (r (s₀ x)).1 = x
    clear hx
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, Submodule.coe_add, hx, hy]
    | single g c =>
      rw [hs₀, map_smul, hrmk, Submodule.coe_smul]
      simp [elt, smul_single']

end Puig

/-- Positive instance: a fusion-compatible equivalence of the principal `2`-block of
`C₂` with itself over `𝔽₂`, built here: `equiv` the restriction of scalars along `twistAlg 1`,
`M = 𝔽₂C₂` of vertex `ΔC₂` (proved in this proof) and source the trivial `𝔽₂ΔC₂`-module.
Catalogue: rt-def-fusion-compatible-equivalence. -/
theorem nonempty_fusionCompatibleEquivalence_C2 :
    Nonempty (FusionHypotheses.FusionCompatibleEquivalence hypC2) := by
  have hb := isBlockIdempotent_one mul_self_C2
  have hν : ∀ g : C₂, (1 : C₂ →* ZMod 2) g * (1 : C₂ →* ZMod 2) g = 1 := fun _ => by simp
  exact ⟨{
    equiv := twistEquiv hb 1 hν
    M := ModuleCat.of (ZMod 2) (LinearMap.range (LinearMap.mulLeft (ZMod 2) (1 : (ZMod 2)[C₂])))
    ρ := twistBlockRep hb 1
    V := ModuleCat.of (ZMod 2) (ZMod 2)
    τ := lineRep ((1 : C₂ →* ZMod 2).comp
      ((MonoidHom.snd C₂ C₂).comp (hypC2.D.subtype.prod hypC2.ι).range.subtype))
    free := inferInstanceAs (Module.Free (ZMod 2) (ZMod 2))
    finite := inferInstanceAs (Module.Finite (ZMod 2) (ZMod 2))
    isEndopermutation := isEndopermutation_lineRep _
    isVertex_source := isVertex_lineRep (RingHom.id _) _
      fun q => Subtype.ext (Prod.ext (mul_self_C2 _) (mul_self_C2 _))
    isSource := ⟨by
        change (twistBlockRep hb 1).IsVertex (((⊤ : Subgroup C₂).subtype.prod
          (⊤ : Subgroup C₂).subtype).range)
        rw [range_prod_subtype]
        exact isVertex_twistRep _ (isVertex_diag hb mul_self_C2),
      isIndecomposable_lineRep (by decide) _,
      isDirectSummand_ind hb 1 hν _ range_prod_subtype⟩
    isIndecomposable := isIndecomposable_twistBlockRep hb 1
    left_one := by rw [map_one]
    right_one := twistBlockRep_right_one hb 1
    link :=
      { toFun x := ⟨twistAlg 1 (x : hb.isIdempotentElem.Corner).1, _, one_mul _⟩
        invFun m := ⟨twistAlg 1 m.1,
          (Subsemigroup.mem_corner_iff hb.isIdempotentElem).2 ⟨one_mul _, mul_one _⟩⟩
        left_inv x := Subtype.ext (twistAlg_twistAlg 1 hν _)
        right_inv m := Subtype.ext (twistAlg_twistAlg 1 hν _)
        map_add' x y := Subtype.ext (map_add _ _ _) }
    link_left c x := Subtype.ext <| by
      rw [twistBlockRep_inl, blockRep_inl_apply hb]
      change twistAlg 1 (twistAlg 1 c.1 * (x : hb.isIdempotentElem.Corner).1) =
        c.1 * twistAlg 1 (x : hb.isIdempotentElem.Corner).1
      rw [map_mul, twistAlg_twistAlg 1 hν]
    link_right c x := Subtype.ext <| by
      rw [twistBlockRep_right_apply hb 1 hν]
      change twistAlg 1 ((x : hb.isIdempotentElem.Corner).1 * c.1) =
        twistAlg 1 (x : hb.isIdempotentElem.Corner).1 * twistAlg 1 c.1
      exact map_mul _ _ _ }⟩

/-- Positive instance: the principal `2`-block of `C₂` is similar to itself (`O = k = 𝔽₂`).
Catalogue: rt-def-similar-pairs. -/
theorem similar_C2 :
    IsSimilarBlockPair (RingHom.id (ZMod 2)) 2 (1 : (ZMod 2)[C₂]) (1 : (ZMod 2)[C₂]) :=
  ⟨hypC2, nonempty_fusionCompatibleEquivalence_C2⟩

section Trivial
variable {K : Type*} [Field K] {G : Type*} [Group G] [Fintype G] [Subsingleton G]

/-- A trivial group has one element.
Catalogue: rt-def-isotypie. -/
theorem card_eq_one : Fintype.card G = 1 :=
  Fintype.card_eq_one_iff.2 ⟨1, fun g => Subsingleton.elim g 1⟩

omit [Fintype G] in
/-- The trivial character lies in `R_K(G, e)` when `e` acts as `1` on it (`e = 1`).
Catalogue: rt-def-isotypie. -/
theorem one_mem_blockCharacters (e : K[G]) (he : e = 1) : (1 : G → K) ∈ blockCharacters e := by
  refine AddSubgroup.subset_closure ⟨FDRep.of (Representation.trivial K G K), by
    rw [he, map_one], ?_⟩
  funext g
  rw [Subsingleton.elim g 1, FDRep.char_one]
  simp

/-- The identity perfect isometry `R_K(G, e) → R_K(G, e)` of a trivial group, `e = 1`.
Catalogue: rt-def-isotypie. -/
noncomputable def idPerfectIsometry (O' : Subring K) (p : ℕ) (e : K[G]) (he : e = 1) :
    PerfectIsometry O' p e e where
  toAddEquiv := AddEquiv.refl _
  inner_map_map _ _ := rfl
  exists_perfect_character := by
    refine ⟨fun _ => 1, AddSubgroup.subset_closure
      ⟨FDRep.of (Representation.trivial K (G × Gᵐᵒᵖ) K), by rw [he, map_one], by
        rw [he, one_def, mapDomain_single, MulOpposite.op_one, ← one_def, map_one], ?_⟩,
      ⟨fun g h => ?_, fun g h => ?_, fun g h _ => ?_⟩,
      fun β => ?_⟩
    · funext gh
      rw [Subsingleton.elim (gh.1, MulOpposite.op gh.2) 1, FDRep.char_one]
      simp
    · rw [Nat.card_of_subsingleton (1 : Subgroup.centralizer ({g} : Set G))]
      simp
    · rw [Nat.card_of_subsingleton (1 : Subgroup.centralizer ({h} : Set G))]
      simp
    · rw [Subsingleton.elim g 1, Subsingleton.elim h 1]
    · funext g
      simp [bimoduleInduction, card_eq_one, Fintype.sum_subsingleton _ g]

/-- A perfect isometry of a trivial group that fixes `R_K(G, f) ∋ 1` has `I^♮ = id`.
Catalogue: rt-def-isotypie. -/
theorem linearExtension_eq {O' : Subring K} {p : ℕ} {e f : K[G]} (I : PerfectIsometry O' p e f)
    (hI : ∀ β, (I.toAddEquiv β : G → K) = β) (h1 : (1 : G → K) ∈ blockCharacters f)
    (γ : G → K) : I.linearExtension γ = γ := by
  have hγ (g : G) : γ = γ g • 1 := funext fun h => by simp [Subsingleton.elim h g]
  funext g
  rw [hγ g, map_smul, I.linearExtension_apply ⟨1, h1⟩, hI]

/-- `I^♮ = id` for the identity perfect isometry of a trivial group.
Catalogue: rt-def-isotypie. -/
theorem idPerfectIsometry_linearExtension (O' : Subring K) (p : ℕ) (e : K[G]) (he : e = 1)
    (γ : G → K) : (idPerfectIsometry O' p e he).linearExtension γ = γ :=
  linearExtension_eq _ (fun _ => rfl) (one_mem_blockCharacters e he) γ

end Trivial

/-- Hypotheses 4.2 for the trivial group (degenerate).
Catalogue: rt-def-standing-fusion-hypotheses-pair-blocks-common-defect-group. -/
noncomputable def hypPUnit : FusionHypotheses (RingHom.id (ZMod 2)) 2 (1 : (ZMod 2)[PUnit.{1}])
    (1 : (ZMod 2)[PUnit.{1}]) :=
  hypSelf fun _ => rfl

/-- Degenerate: the identity isotypy of the trivial group (`O = K = 𝔽₂`).
Catalogue: rt-def-isotypie. -/
noncomputable def isotypyPUnit : hypPUnit.Isotypy (ZMod 2) where
  toPerfectIsometry := idPerfectIsometry _ _ _ (map_one _)
  localIso _ _ := idPerfectIsometry _ _ _ (map_one _)
  comm P _ u _ β _ := by
    rw [idPerfectIsometry_linearExtension]
    exact (idPerfectIsometry_linearExtension _ _ _ _ _).symm
  localIso_bot _ β _ := by
    funext c
    exact (congrFun (idPerfectIsometry_linearExtension _ _ _ _ _) c).trans
      (congrFun (idPerfectIsometry_linearExtension _ _ _ _ β) c.1).symm

/-- Degenerate: the identity recursive isotypy of the trivial group (`O = K = 𝔽₂`).
Catalogue: rt-def-recursive-definition-isotypy. -/
noncomputable def recursiveIsotypyPUnit : hypPUnit.RecursiveIsotypy (ZMod 2) where
  iso _ := idPerfectIsometry _ _ _ (map_one _)
  comm P x _ β _ := by
    refine (congrArg (fun γ => decompositionMap 2 (ZMod 2) _ _ (Function.extend Subtype.val γ 0))
      (idPerfectIsometry_linearExtension _ _ _ _ β)).trans ?_
    exact (idPerfectIsometry_linearExtension _ _ _ _ _).symm

/-- Degenerate: the trivial group carries a recursive isotypy (the identity) over `𝔽₂`.
Catalogue: rt-def-recursive-definition-isotypy. -/
theorem nonempty_recursiveIsotypy_pUnit : Nonempty (hypPUnit.RecursiveIsotypy (ZMod 2)) :=
  ⟨recursiveIsotypyPUnit⟩

end IsotypyModels

namespace ComplementaryLemmas

section Extension

variable {K : Type*} [Field K] {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
  {O : Subring K} {p : ℕ} {e : K[G]} {f : K[H]} (I : PerfectIsometry O p e f)

/-- In characteristic `0`, `I^♮` vanishes on the functions orthogonal to the characters of `f`.
Catalogue: rt-def-isotypie. -/
theorem linearExtension_eq_zero [CharZero K] {β : H → K}
    (hβ : ∀ χ ∈ blockCharacters f, classFunctionInner χ β = 0) : I.linearExtension β = 0 := by
  have h : ∃! L : (H → K) →ₗ[K] (G → K), (∀ β : blockCharacters f, L β = (I.toAddEquiv β : G → K)) ∧
      ∀ β, (∀ χ ∈ blockCharacters f, classFunctionInner χ β = 0) → L β = 0 := by
    simpa only [I.linearExtension_apply] using existsUnique_linearMap_orthogonal f I.linearExtension
  rw [PerfectIsometry.linearExtension, dif_pos h]
  exact h.choose_spec.1.2 β hβ

/-- Uniqueness: if the field is large enough for `H`, every linear map that extends `I` agrees with
`I^♮` on the class functions of the block `f`.
Catalogue: rt-def-isotypie. -/
theorem eq_linearExtension (hH : (Nat.card H : K) ≠ 0) (hK : ∀ S : Ideal K[H], IsSimpleModule K[H] S →
      Function.Surjective (algebraMap K (Module.End K[H] S))) (hf : IsIdempotentElem f)
    (hc : IsMulCentral f) (L : (H → K) →ₗ[K] (G → K))
    (hL : ∀ β : blockCharacters f, L β = (I.toAddEquiv β : G → K)) {β : H → K}
    (hβ : β ∈ blockClassFunctions f) : L β = I.linearExtension β := by
  rw [← span_blockCharacters hH hK hf hc] at hβ
  exact LinearMap.eqOn_span (f := L) (g := I.linearExtension)
    (fun χ hχ => (hL ⟨χ, hχ⟩).trans (I.linearExtension_apply ⟨χ, hχ⟩).symm) hβ

/-- If the field is large enough, the identity of the characters of a block extends to the identity
of its class functions.
Catalogue: rt-def-isotypie. -/
theorem linearExtension_eq_self (hH : (Nat.card H : K) ≠ 0) (hK : ∀ S : Ideal K[H],
      IsSimpleModule K[H] S → Function.Surjective (algebraMap K (Module.End K[H] S)))
    (hf : IsIdempotentElem f) (hc : IsMulCentral f) (I : PerfectIsometry O p f f)
    (hI : ∀ β, (I.toAddEquiv β : H → K) = β) {β : H → K} (hβ : β ∈ blockClassFunctions f) :
    I.linearExtension β = β :=
  (eq_linearExtension I hH hK hf hc LinearMap.id (fun β => (hI β).symm) hβ).symm

end Extension

/-- The cyclic group of order three over the rationals, a field that is not large enough: there the
identity of the characters extends to the mean of a function and its reflection. Catches an
arbitrary choice among the linear extensions.
Catalogue: rt-def-isotypie. -/
theorem linearExtension_rat (O : Subring ℚ) (p : ℕ) (I : PerfectIsometry O p
      (1 : ℚ[Multiplicative (ZMod 3)]) (1 : ℚ[Multiplicative (ZMod 3)]))
    (hI : ∀ β, (I.toAddEquiv β : Multiplicative (ZMod 3) → ℚ) = β)
    (β : Multiplicative (ZMod 3) → ℚ) (g : Multiplicative (ZMod 3)) :
    I.linearExtension β g = (β g + β g⁻¹) / 2 := by
  classical
  let G := Multiplicative (ZMod 3)
  let t : G := .ofAdd 1
  have h₁ : (1 : G → ℚ) ∈ blockCharacters (1 : ℚ[G]) := AddSubgroup.subset_closure
    ⟨FDRep.of (Representation.trivial ℚ G ℚ), map_one _, funext fun g => by
      simp [FDRep.character]⟩
  have h₂ : (fun g : G => if g = 1 then (Fintype.card G : ℚ) else 0) ∈
      blockCharacters (1 : ℚ[G]) := AddSubgroup.subset_closure
    ⟨FDRep.of ((translationRep (MonoidHom.fst G Gᵐᵒᵖ)).ρ.comp (MonoidHom.inl G Gᵐᵒᵖ)), map_one _,
      funext fun g => Eq.trans (by congr) (character_translationRep (.fst G Gᵐᵒᵖ) (g, 1)).symm⟩
  have h₃ (χ : G → ℚ) (hχ : χ ∈ blockCharacters (1 : ℚ[G])) (g : G) : χ g⁻¹ = χ g := by
    refine AddSubgroup.closure_induction (p := fun χ _ => χ g⁻¹ = χ g) ?_ rfl
      (fun x y _ _ hx hy => congrArg₂ (· + ·) hx hy) (fun x _ hx => congrArg Neg.neg hx) hχ
    rintro _ ⟨V, -, rfl⟩
    exact character_inv V g
  have h₄ : I.linearExtension (fun g => β g - β g⁻¹) = 0 := linearExtension_eq_zero I fun χ hχ => by
    have h := Fintype.sum_equiv (Equiv.inv G) (fun g => χ g * β g⁻¹) (fun g => χ g * β g)
      fun g => by simp [h₃ χ hχ]
    simp only [classFunctionInner, inv_inv, mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 (congrArg _ h)
  have h₅ : β = ((β t + β t⁻¹) / 2) • (1 : G → ℚ) + ((β 1 - (β t + β t⁻¹) / 2) / 3) •
      (fun g : G => if g = 1 then (Fintype.card G : ℚ) else 0) +
      (1 / 2 : ℚ) • fun g => β g - β g⁻¹ := by
    have h : ∀ g : G, g = 1 ∨ g = t ∨ g = t⁻¹ := by decide
    funext g
    rcases h g with rfl | rfl | rfl
    · simp [G]
    · simp [G, t]
      ring
    · simp [G, t]
      ring
  have h₆ (χ : G → ℚ) (hχ : χ ∈ blockCharacters (1 : ℚ[G])) : I.linearExtension χ = χ :=
    (I.linearExtension_apply ⟨χ, hχ⟩).trans (hI _)
  have h₇ := congrFun (congrArg I.linearExtension h₅) g
  rw [map_add, map_add, map_smul, map_smul, map_smul, h₄, h₆ _ h₁, h₆ _ h₂] at h₇
  have h₈ := congrFun h₅ g
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_zero, Pi.zero_apply] at h₇ h₈
  linarith

end ComplementaryLemmas
