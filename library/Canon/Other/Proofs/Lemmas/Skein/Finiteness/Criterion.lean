import Canon.Other.Proofs.Lemmas.LinearAlgebra.RankOneFinite
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.Pairing
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.Variation
import Canon.Other.Proofs.Lemmas.Skein.MapIsotopy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A criterion for finiteness of skein modules

Let two disjoint open pieces of a manifold be given, such that every compact set missing a subset
of the first can be moved into the second by an isotopy preserving that subset. Suppose that the
links of the second piece of bounded variation are spanned by few links of bounded variation, and
that in the first piece there are many combinations of links near the subset, which are told apart
by pairing with links of bounded variation away from it. If the two numbers grow at the same rate,
the skein module of the manifold has finite dimension.
-/

noncomputable section

open Set Function Submodule
open scoped Manifold ContDiff

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  (o : ManifoldOrientation I M) {K : Type*} [Field K] {A : Kˣ}

/-- The inclusion of an open piece, applied to a link. -/
def pieceLink {U : TopologicalSpace.Opens M} (L : FramedLink I U) : FramedLink I M :=
  L.map contMDiff_subtype_val Subtype.val_injective (injective_mfderiv_opens_val_of_isManifold U)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A link of an open piece lies in it. -/
lemma image_pieceLink_subset {U : TopologicalSpace.Opens M} (L : FramedLink I U) :
    (pieceLink L).image ⊆ U := by
  rw [pieceLink, FramedLink.image_map]
  exact image_subset_iff.2 fun x _ => x.2

/-- A family of probes in the open piece `U₁` for level `N`: links in the compact set `Q`, and a
family indexed by `Fin (D N)` of combinations of links inside any given neighbourhood of `G`,
which combinations of the probes tell apart. -/
def HasProbes (U₁ : TopologicalSpace.Opens M) (G Q : Set M) (A : Kˣ)
    (P : ℕ → Set (FramedLink I U₁)) (D : ℕ → ℕ) : Prop :=
  ∀ N, ∀ W : Set M, IsOpen W → G ⊆ W → ∃ (κ : ℕ) (b : Fin κ → FramedLink I U₁)
    (hd : ∀ L ∈ P N, ∀ k, Disjoint L.image (b k).image)
    (coef : Fin (D N) → Fin κ → K), (∀ L ∈ P N, (pieceLink L).image ⊆ Q) ∧
    (∀ k, (pieceLink (b k)).image ⊆ W) ∧
    ∀ s, ∃ (n : ℕ) (l : Fin n → FramedLink I U₁) (hl : ∀ i, l i ∈ P N) (a : Fin n → K),
      ∀ t, ∑ i, ∑ k, (a i * coef t k) •
          SkeinModule.mk (o.restrict U₁) K A ((l i).union (b k) (hd _ (hl i) k)) =
        if s = t then SkeinModule.mk (o.restrict U₁) K A (.emptyLink I U₁) else 0

variable {o}

/-- Two disjoint pieces of which the first carries enough probes and the second is spanned by few
links make the skein module finite-dimensional. -/
theorem finite_of_probes {U₁ U₂ : TopologicalSpace.Opens M} (hU : Disjoint (U₁ : Set M) U₂)
    {G : Set M} (hG : G ⊆ U₁)
    (hoff : span K (SkeinModule.mk o K A '' {L | Disjoint L.image G}) = ⊤)
    (hcarry : ∀ C, IsCompact C → Disjoint C G → ∃ g : ℝ → M → M,
      ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => g p.1 p.2) ∧ (∀ s, Injective (g s)) ∧
      (∀ s p, Injective (mfderiv I I (g s) p)) ∧ g 0 = id ∧ (∀ s, g s '' G = G) ∧ g 1 '' C ⊆ U₂)
    {Q₁ Q₂ : Set M} (hQ₁ : IsCompact Q₁) (hQ₁G : Disjoint Q₁ G) (hQ₂ : IsCompact Q₂)
    (hQ₂U : Q₂ ⊆ U₂)
    {P : ℕ → Set (FramedLink I U₁)} {D₁ : ℕ → ℕ} (hP : HasProbes o U₁ G Q₁ A P D₁)
    (hPvar : ∀ h : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ h →
      ∃ C : ℕ, ∀ N, ∀ L ∈ P N, (pieceLink L).variation h ≤ C * (N + 1))
    {ι : Type*} [Finite ι] {φ : ι → M → ℝ} (hφ : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (φ j))
    {S : ℕ → Set (FramedLink I U₂)} {D₂ : ℕ → ℕ} (hS : ∀ N, (S N).Finite)
    (hScard : ∀ N, (S N).ncard ≤ D₂ N) (hSQ : ∀ N, ∀ L ∈ S N, (pieceLink L).image ⊆ Q₂)
    (hSvar : ∀ h : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ h →
      ∃ C : ℕ, ∀ N, ∀ L ∈ S N, (pieceLink L).variation h ≤ C * (N + 1))
    (hspan : ∀ N : ℕ, ∀ L : FramedLink I U₂, (∀ j, (pieceLink L).variation (φ j) ≤ N) →
      SkeinModule.mk (o.restrict U₂) K A L ∈
        span K (SkeinModule.mk (o.restrict U₂) K A '' S N))
    (hD₁ : ∀ N, 1 ≤ D₁ N) (hD : ∀ k : ℕ, ∃ C, ∀ n, ∃ m ≥ n, D₂ (k * (m + 1)) ≤ C * D₁ m) :
    Module.Finite K (SkeinModule o K A) := by
  classical
  have hQ₂G : Disjoint Q₂ G := (hU.symm.mono hQ₂U hG)
  set C₀ := Q₁ ∪ Q₂
  obtain ⟨g₀, hg₀, hg₀inj, hg₀imm, hg₀0, hg₀G, hg₀C⟩ :=
    hcarry C₀ (hQ₁.union hQ₂) (disjoint_union_left.2 ⟨hQ₁G, hQ₂G⟩)
  -- the isotopy, stationary outside the unit interval of times
  set g : ℝ → M → M := fun s => g₀ (Real.smoothTransition s) with hgdef
  have hg : ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => g p.1 p.2 :=
    hg₀.comp ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hg0 : g 0 = id := by simp only [hgdef, Real.smoothTransition.zero, hg₀0]
  have hg1 : g 1 = g₀ 1 := by simp only [hgdef, Real.smoothTransition.one]
  have hgs : ∀ s, ContMDiff I I ∞ (g s) := fun s =>
    hg.comp (contMDiff_const.prodMk contMDiff_id)
  set Sw : Set M := (fun p : ℝ × M => g₀ p.1 p.2) '' (Icc 0 1 ×ˢ C₀)
  have hSw : IsCompact Sw := (isCompact_Icc.prod (hQ₁.union hQ₂)).image hg₀.continuous
  have hgSw : ∀ s, g s '' C₀ ⊆ Sw := by
    rintro s _ ⟨x, hx, rfl⟩
    exact ⟨(_, x), ⟨⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩, hx⟩, rfl⟩
  have hSwG : Disjoint Sw G := by
    rw [disjoint_left]
    rintro _ ⟨⟨s, x⟩, ⟨-, hx⟩, rfl⟩ hxG
    obtain ⟨y, hy, hyx⟩ := (hg₀G s).symm ▸ hxG
    exact (disjoint_union_left.2 ⟨hQ₁G, hQ₂G⟩).notMem_of_mem_left hx (hg₀inj s hyx ▸ hy)
  set W : Set M := (U₁ : Set M) ∩ Swᶜ with hWdef
  have hW : IsOpen W := U₁.2.inter hSw.isClosed.isOpen_compl
  have hGW : G ⊆ W := subset_inter hG hSwG.subset_compl_left
  -- variations after the isotopy
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, ∀ j N, ∀ L ∈ P N, ∀ n ≤ N, ∀ z ∈ S n,
      (pieceLink L).variation (φ j ∘ g 1) + (pieceLink z).variation (φ j ∘ g 1) ≤
        (k₀ * (N + 1) : ℕ) := by
    have := Fintype.ofFinite ι
    choose C hC using fun j => hPvar _ ((hφ j).comp (hgs 1))
    choose C' hC' using fun j => hSvar _ ((hφ j).comp (hgs 1))
    refine ⟨∑ j, (C j + C' j), fun j N L hL n hn z hz => ?_⟩
    have h2 : (C' j : ℝ) * (n + 1) ≤ C' j * (N + 1) := by gcongr
    refine (add_le_add (hC j N L hL) ((hC' j n z hz).trans h2)).trans ?_
    push_cast
    rw [← add_mul]
    gcongr
    exact Finset.single_le_sum (f := fun j => ((C j : ℝ) + C' j)) (fun _ _ => by positivity)
      (Finset.mem_univ j)
  obtain ⟨Cd, hCd⟩ := hD k₀
  -- the exhaustion
  set emb : SkeinModule (o.restrict U₂) K A →ₗ[K] SkeinModule o K A :=
    SkeinModule.map K A contMDiff_subtype_val Subtype.val_injective
      (o.isOrientationPreserving_restrict U₂)
  set Wl : ℕ → Submodule K (SkeinModule o K A) := fun N =>
    ⨆ n ≤ N, (span K (SkeinModule.mk (o.restrict U₂) K A '' S n)).map emb with hWl
  have hmono : Monotone Wl := fun a b hab =>
    iSup₂_le fun n hn => le_iSup₂_of_le n (hn.trans hab) le_rfl
  have htop : ⨆ n, Wl n = ⊤ := by
    refine eq_top_iff.2 (hoff ▸ span_le.2 ?_)
    rintro _ ⟨L, hL, rfl⟩
    obtain ⟨f, hf, hfinj, hfimm, hf0, -, hfU⟩ :=
      hcarry L.image (FramedLink.isCompact_image L) hL
    have hfs : ∀ s, ContMDiff I I ∞ (f s) := fun s =>
      hf.comp (contMDiff_const.prodMk contMDiff_id)
    obtain ⟨x, hx⟩ := (L.map (hfs 1) (hfinj 1) (hfimm 1)).exists_map_val_eq U₂
      (by rw [FramedLink.image_map]; exact hfU)
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ j, (pieceLink x).variation (φ j) ≤ N := by
      have := Fintype.ofFinite ι
      obtain ⟨N, hN⟩ := exists_nat_ge (∑ j, (pieceLink x).variation (φ j))
      exact ⟨N, fun j => le_trans
          (Finset.single_le_sum (f := fun j => (pieceLink x).variation (φ j))
        (fun i _ => FramedLink.variation_nonneg _ _) (Finset.mem_univ j)) hN⟩
    have he : SkeinModule.mk o K A L = emb (SkeinModule.mk (o.restrict U₂) K A x) := by
      rw [SkeinModule.map_mk, hx]
      have hid : ∀ p : M, Injective (mfderiv I I (id : M → M) p) := fun p => by
        rw [mfderiv_id]; exact injective_id
      have h0 : L.IsIsotopic (L.map contMDiff_id injective_id hid) :=
        FramedLink.isIsotopic_of_support_eq
          (by rw [FramedLink.support_map, tangentMap_id, image_id])
      exact SkeinModule.mk_eq_mk_of_isIsotopic (.trans _ _ _ h0 (.rel _ _
        (L.isotopyStep_map_family hf hfinj hfimm hf0 rfl _ _ _ _ _ _)))
    rw [SetLike.mem_coe, he]
    exact mem_iSup_of_mem N (le_iSup₂_of_le (f := fun n (_ : n ≤ N) =>
      (span K (SkeinModule.mk (o.restrict U₂) K A '' S n)).map emb) N le_rfl le_rfl
      (mem_map_of_mem (hspan N x hN)))
  -- the pairings
  choose κ b hd coef hPQ hbW hid using fun N => hP N W hW hGW
  have hbU : ∀ N i, Disjoint (pieceLink (b N i)).image U₂ := fun N i =>
    hU.mono_left ((hbW N i).trans inter_subset_left)
  set T : ∀ N, SkeinModule (o.restrict U₂) K A →ₗ[K] Fin (D₁ N) → SkeinModule o K A := fun N =>
    LinearMap.pi fun t => ∑ i, coef N t i •
      (LinearMap.proj i).comp (pairingMap K A U₂ (fun i => pieceLink (b N i)) (hbU N))
  have : ∀ N, Nonempty (Fin (D₁ N)) := fun N => ⟨⟨0, hD₁ N⟩⟩
  have hfinS : ∀ N, Module.Finite K
      (span K (SkeinModule.mk (o.restrict U₂) K A '' S (k₀ * (N + 1)))) := fun N =>
    FiniteDimensional.span_of_finite K ((hS _).image _)
  refine finite_of_frequently_single_mem hmono htop T
    (fun N => span K (SkeinModule.mk (o.restrict U₂) K A '' S (k₀ * (N + 1)))) Cd (fun n => ?_) ?_
  · obtain ⟨m, hm, hmD⟩ := hCd n
    refine ⟨m, hm, ?_⟩
    rw [Fintype.card_fin]
    refine le_trans ?_ hmD
    have hfin := (hS (k₀ * (m + 1))).image (SkeinModule.mk (o.restrict U₂) K A)
    have := hfin.fintype
    refine (finrank_span_le_card _).trans ?_
    rw [← ncard_eq_toFinset_card']
    exact (ncard_image_le (hS _)).trans (hScard _)
  intro m v hv s
  obtain ⟨n, l, hl, a, hla⟩ := hid m s
  suffices hz : ∀ n' ≤ m, ∀ z ∈ S n', Pi.single s (emb (SkeinModule.mk (o.restrict U₂) K A z)) ∈
      (span K (SkeinModule.mk (o.restrict U₂) K A '' S (k₀ * (m + 1)))).map (T m) by
    have : Wl m ≤ comap (LinearMap.single K (fun _ : Fin (D₁ m) => SkeinModule o K A) s)
        ((span K (SkeinModule.mk (o.restrict U₂) K A '' S (k₀ * (m + 1)))).map (T m)) := by
      refine iSup₂_le fun n' hn' => ?_
      rw [map_le_iff_le_comap, span_le]
      rintro _ ⟨z, hzS, rfl⟩
      exact hz n' hn' z hzS
    exact this hv
  intro n' hn' z hzS
  have hzl : ∀ i, Disjoint (pieceLink z).image (pieceLink (l i)).image := fun i =>
    hU.symm.mono (image_pieceLink_subset z) (image_pieceLink_subset (l i))
  have hx : ∀ i, ((pieceLink z).union (pieceLink (l i)) (hzl i)).image ⊆ C₀ := fun i => by
    rw [FramedLink.image_union]
    exact union_subset ((hSQ n' z hzS).trans subset_union_right)
      ((hPQ m _ (hl i)).trans subset_union_left)
  have hd₀ : ∀ i k, Disjoint ((pieceLink z).union (pieceLink (l i)) (hzl i)).image
      (pieceLink (b m k)).image := fun i k => by
    refine disjoint_left.2 fun y hy hyb => ?_
    exact (hbW m k hyb).2 (hgSw 0 ⟨y, hx i hy, congrFun hg0 y⟩)
  have key : ∀ i, ∃ x' : FramedLink I U₂,
      SkeinModule.mk (o.restrict U₂) K A x' ∈
        span K (SkeinModule.mk (o.restrict U₂) K A '' S (k₀ * (m + 1))) ∧
      ∀ k, pairingMap K A U₂ (fun k => pieceLink (b m k)) (hbU m)
        (SkeinModule.mk (o.restrict U₂) K A x') k =
          SkeinModule.mk o K A (((pieceLink z).union (pieceLink (l i)) (hzl i)).union
            (pieceLink (b m k)) (hd₀ i k)) := fun i => by
    obtain ⟨x', hx', hpair⟩ := exists_pairingMap_eq (o := o) (R := K) (A := A) (U := U₂)
      (b := fun k => pieceLink (b m k)) (hbU m) ((pieceLink z).union (pieceLink (l i)) (hzl i))
      hg (fun s => hg₀inj _) (fun s => hg₀imm _) hg0
      (hg1 ▸ (image_mono (hx i)).trans hg₀C) (b₀ := fun k => pieceLink (b m k))
      (k := fun _ _ => id) (fun _ => contMDiff_snd) (fun _ _ => injective_id)
      (fun _ _ p => by rw [mfderiv_id]; exact injective_id) (fun _ => rfl)
      (fun k => by rw [tangentMap_id, image_id])
      (fun k s => by
        rw [image_id]
        exact disjoint_left.2 fun y hy hyb =>
          (hbW m k hyb).2 (hgSw s (image_mono (hx i) hy)))
      (hd₀ i)
    refine ⟨x', hspan _ x' fun j => ?_, hpair⟩
    rw [show pieceLink x' = _ from hx', FramedLink.variation_map, FramedLink.variation_union,
      add_comm]
    exact hk₀ j m _ (hl i) n' hn' z hzS
  choose x' hx'S hx'T using key
  refine ⟨∑ i, a i • SkeinModule.mk (o.restrict U₂) K A (x' i),
    sum_mem fun i _ => smul_mem _ _ (hx'S i), funext fun t => ?_⟩
  -- the identity in the first piece, put beside the link of the second
  set u := SkeinModule.unionMap K A (o := o.restrict U₁) (o' := o) contMDiff_subtype_val
    Subtype.val_injective (o.isOrientationPreserving_restrict U₁) (pieceLink z)
    (by rw [Subtype.range_coe]; exact hU.symm.mono_left (image_pieceLink_subset z))
  have hu := congrArg u (hla t)
  simp only [map_sum, map_smul] at hu
  have hleft : ∀ i k, u (SkeinModule.mk (o.restrict U₁) K A
      ((l i).union (b m k) (hd m _ (hl i) k))) =
      pairingMap K A U₂ (fun k => pieceLink (b m k)) (hbU m)
        (SkeinModule.mk (o.restrict U₂) K A (x' i)) k := fun i k => by
    rw [hx'T, SkeinModule.unionMap_mk]
    refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
    simp only [FramedLink.support_union, pieceLink, FramedLink.support_map, image_union]
    ac_rfl
  simp only [hleft] at hu
  calc T m (∑ i, a i • SkeinModule.mk (o.restrict U₂) K A (x' i)) t
      = ∑ i, ∑ k, (a i * coef m t k) • pairingMap K A U₂ (fun k => pieceLink (b m k)) (hbU m)
          (SkeinModule.mk (o.restrict U₂) K A (x' i)) k := by
        simp only [T, map_sum, map_smul, LinearMap.pi_apply, LinearMap.sum_apply,
            LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
          Finset.smul_sum, mul_smul]
    _ = _ := hu
    _ = (Pi.single s (emb (SkeinModule.mk (o.restrict U₂) K A z)) :
          Fin (D₁ m) → SkeinModule o K A) t := by
        rcases eq_or_ne s t with rfl | hst
        · rw [if_pos rfl, Pi.single_eq_same, SkeinModule.unionMap_mk, SkeinModule.map_mk]
          exact SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.empty_union _ _ rfl _)
        · rw [if_neg hst, map_zero, Pi.single_eq_of_ne hst.symm]

end Canon.Skein
