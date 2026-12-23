/-
A curve whose images can be moved off it gives a preserved multicurve.
-/
import Canon.Surface.NielsenThurstonTypes
import Canon.Surface.NielsenThurstonTypes.Proofs.Reducible.CurveBound
import Canon.Surface.NielsenThurstonTypes.Proofs.Reducible.CurveMotion
import Canon.Lemmas.Surface.PuncturedType

/-!
# Orbits of essential curves

Let `ψ` be a homeomorphism of a punctured surface of negative Euler characteristic and let every
image `ψ^k C`, `k > 0`, of an essential curve be freely homotopic to a loop which misses `C`.
Then finitely many of the images are pairwise disjointisable, so, as only boundedly many classes
are, the classes are periodic, and members of one period chosen at once disjoint are a multicurve
which `ψ` carries to an isotopic one.

* `Surface.IsPuncturedSurface.exists_isEssentialMulticurve_of_orbit`: the statement.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval

namespace Surface

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] [IsManifold (𝓡 2) ∞ N]
  {U : TopologicalSpace.Opens N}

omit [CompactSpace N] [IsManifold (𝓡 2) ∞ N] in
/-- Parametrisations of ambient isotopic curves are freely homotopic up to direction. -/
theorem exists_sign_loopHomotopic_of_image_eq {G : I → U ≃ₜ U}
    (hG : Continuous fun p : I × U => G p.1 p.2) (h0 : G 0 = Homeomorph.refl U) {γ : ℝ → U}
    (hγ : Continuous γ) (hγp : Periodic γ 1) (hγi : ∀ s t, γ s = γ t → ∃ m : ℤ, t = s + m)
    {x : Canon.SimpleClosedCurve (𝓡 2) U} (hx : G 1 '' range γ = x.range) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic γ fun t => x.toFun (ε * t) :=
  exists_sign_loopHomotopic_of_isotopicB hγ hγp hγi x.contMDiff_toFun.continuous x.periodic
    x.injective_mod (IsotopicB.of_ambientIsotopic ⟨G, hG, h0, hx⟩)

/-- The open form of `Surface.IsPuncturedSurface.exists_isEssentialMulticurve_of_orbit`. -/
theorem exists_isEssentialMulticurve_of_orbit_opens [ConnectedSpace U]
    (o : Canon.ManifoldOrientation (𝓡 2) U) (B : ℕ)
    (hB : ∀ (n : ℕ) (x : Fin n → Canon.SimpleClosedCurve (𝓡 2) U),
      (Pairwise fun i j => Disjoint (x i).range (x j).range) →
      (∀ i z, ¬ LoopHomotopic (x i).toFun fun _ => z) →
      (∀ i j, i ≠ j → ¬ (x i).IsHomotopicTo (x j)) → n ≤ B)
    (ψ : U ≃ₜ U) {γ : ℝ → U} (hγ : Continuous γ) (hγp : Periodic γ 1)
    (hγi : ∀ s t, γ s = γ t → ∃ m : ℤ, t = s + m) (hess : IsEssentialCurve (range γ))
    (hoff : ∀ k, 0 < k → ∃ χ : ℝ → U,
      LoopHomotopic (⇑(ψ ^ k) ∘ γ) χ ∧ Disjoint (range χ) (range γ)) :
    ∃ 𝒞 : Set (Set U), IsEssentialMulticurve 𝒞 ∧ IsotopicB (ψ '' ⋃₀ 𝒞) (⋃₀ 𝒞) := by
  classical
  -- the images and their smooth members
  set T : ℕ → ℝ → U := fun k => ⇑(ψ ^ k) ∘ γ with hT
  have hTc : ∀ k, Continuous (T k) := fun k => (ψ ^ k).continuous.comp hγ
  have hTp : ∀ k, Periodic (T k) 1 := fun k t => congrArg (⇑(ψ ^ k)) (hγp t)
  have hTi : ∀ k s t, T k s = T k t → ∃ m : ℤ, t = s + m := fun k s t e =>
    hγi s t ((ψ ^ k).injective e)
  have hTadd : ∀ a b, T (a + b) = ⇑(ψ ^ a) ∘ T b := fun a b => by
    funext t
    simp only [hT, comp_apply, pow_add]
    rfl
  have hTsucc : ∀ k, T (k + 1) = ψ ∘ T k := fun k => by
    rw [add_comm, hTadd, pow_one]
  choose x G hG h0 hfix hx using fun k => exists_smooth_curve_of_opens U
    (isSimpleClosedCurve_range_of_periodic (hTc k) (hTp k) (hTi k)) isClosed_empty
    (disjoint_empty _)
  have hTx : ∀ k, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic (T k) fun t => (x k).toFun (ε * t) :=
    fun k => exists_sign_loopHomotopic_of_image_eq (hG k) (h0 k) (hTc k) (hTp k) (hTi k) (hx k)
  have hxT : ∀ k, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic (x k).toFun fun t => T k (ε * t) :=
    fun k => exists_sign_loopHomotopic_symm (hTx k)
  -- no image is null-homotopic
  have hnull : ∀ k z, ¬ LoopHomotopic (x k).toFun fun _ => z := fun k z hz => by
    have hx0 : ¬ BoundsDisk (x 0).range := fun hb => hess.2.1 <| by
      rw [← hx 0, show T 0 = γ by funext t; simp [hT]] at hb
      exact (boundsDisk_image_homeomorph (G 0 1) _).1 hb
    obtain ⟨δ, hδ, h2⟩ := hTx k
    have hTk : LoopHomotopic (T k) fun _ => z := h2.trans (hz.comp_mul hδ)
    have hT0 : LoopHomotopic (T 0) fun _ => (ψ ^ k).symm z := by
      have := hTk.comp (ψ ^ k).symm.continuous
      simpa [comp_def, hT] using this
    obtain ⟨η, hη, h3⟩ := hxT 0
    exact (x 0).not_loopHomotopic_const_of_not_boundsDisk o hx0 _
      (h3.trans (hT0.comp_mul hη))
  -- later images can be moved off earlier ones
  have hmove : ∀ i j, i < j → ∃ χ : ℝ → U,
      (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic (x j).toFun fun t => χ (ε * t)) ∧
        Disjoint (x i).range (range χ) := by
    intro i j hij
    obtain ⟨χ, hχ, hd⟩ := hoff (j - i) (Nat.sub_pos_of_lt hij)
    refine ⟨G i 1 ∘ ⇑(ψ ^ i) ∘ χ, exists_sign_loopHomotopic_trans (hxT j) ?_, ?_⟩
    · refine ⟨1, .inl rfl, ?_⟩
      have h1 : LoopHomotopic (T j) (⇑(ψ ^ i) ∘ χ) := by
        rw [← Nat.add_sub_cancel' hij.le, hTadd]
        exact hχ.comp (ψ ^ i).continuous
      obtain ⟨H, hHc, hH0, hH1, hHp⟩ := h1
      have hχc : Continuous fun t => (ψ ^ i) (χ t) :=
        (hHc.comp (continuous_const.prodMk continuous_id)).congr hH1
      have hχp : ∀ t, (ψ ^ i) (χ (t + 1)) = (ψ ^ i) (χ t) := fun t =>
        (hH1 _).symm.trans ((hHp 1 t).trans (hH1 t))
      have h2 : LoopHomotopic (fun t => (ψ ^ i) (χ t)) fun t => G i 1 ((ψ ^ i) (χ t)) :=
        ⟨fun q => G i (projIcc (0 : ℝ) 1 zero_le_one q.1) ((ψ ^ i) (χ q.2)),
          (hG i).comp (((continuous_projIcc (h := zero_le_one' ℝ)).comp continuous_fst).prodMk
            (hχc.comp continuous_snd)),
          fun t => by simp [projIcc_left, h0], fun t => by simp [projIcc_right],
          fun u t => by simp only [hχp t]⟩
      simpa [comp_def] using LoopHomotopic.trans ⟨H, hHc, hH0, hH1, hHp⟩ h2
    · rw [← hx i, show T i = ⇑(ψ ^ i) ∘ γ from rfl]
      simp only [range_comp]
      exact (disjoint_image_iff (G i 1).injective).2
        ((disjoint_image_iff (ψ ^ i).injective).2 hd.symm)
  -- members in different classes, chosen at once, are disjoint
  have hfam : ∀ n, (∀ i j : Fin n, i < j → ¬ (x i).IsHomotopicTo (x j)) →
      ∃ d : Fin n → Canon.SimpleClosedCurve (𝓡 2) U, (∀ i, (d i).IsHomotopicTo (x i)) ∧
        Pairwise fun i j => Disjoint (d i).range (d j).range := by
    intro n _
    obtain ⟨d, hd, hdx⟩ := Canon.SimpleClosedCurve.exists_isMinimalFamily o
      (fun i : Fin n => x i) fun i => hnull i
    refine ⟨d, hdx, fun i j hij => ?_⟩
    wlog hlt : i < j generalizing i j
    · exact (this j i hij.symm (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hij))).symm
    obtain ⟨χ, hχ, hdis⟩ := hmove i j hlt
    exact hd.disjoint_range_of_loop o hij ((hdx i).not_null (hnull i)) (hdx i)
      (exists_sign_loopHomotopic_trans (hdx j) hχ) hdis
  -- the classes are periodic
  have hshift : ∀ i j, i ≤ j → (x i).IsHomotopicTo (x j) → (x 0).IsHomotopicTo (x (j - i)) := by
    intro i j hij h
    obtain ⟨ε, hε, hh⟩ :=
      exists_sign_loopHomotopic_trans (exists_sign_loopHomotopic_trans (hTx i) h) (hxT j)
    refine exists_sign_loopHomotopic_trans (hxT 0)
      (exists_sign_loopHomotopic_trans ⟨ε, hε, ?_⟩ (hTx (j - i)))
    have := hh.comp (ψ ^ i).symm.continuous
    have e0 : ⇑(ψ ^ i).symm ∘ T i = T 0 := by
      funext t
      simp [hT]
    have e1 : (⇑(ψ ^ i).symm ∘ fun t => T j (ε * t)) = fun t => T (j - i) (ε * t) := by
      funext t
      conv_lhs => rw [← Nat.add_sub_cancel' hij, hTadd]
      simp
    rwa [e0, e1] at this
  have hex : ∃ m, 0 < m ∧ (x 0).IsHomotopicTo (x m) := by
    by_contra hno
    have hne : ∀ i j : ℕ, i < j → ¬ (x i).IsHomotopicTo (x j) := fun i j hij h =>
      hno ⟨j - i, Nat.sub_pos_of_lt hij, hshift i j hij.le h⟩
    obtain ⟨d, hd, hdd⟩ := hfam (B + 1) fun i j hij => hne i j hij
    refine Nat.not_succ_le_self B (hB _ d hdd (fun i => (hd i).not_null (hnull i))
      fun i j hij h => ?_)
    have h' : (x i).IsHomotopicTo (x j) := ((hd i).symm.trans h).trans (hd j)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    exacts [hne i j hlt h', hne j i hgt h'.symm]
  set m := Nat.find hex
  obtain ⟨hm, hper⟩ := Nat.find_spec hex
  have hne : ∀ i j : Fin m, i < j → ¬ (x i).IsHomotopicTo (x j) := fun i j hij h =>
    Nat.find_min hex (show (j : ℕ) - i < m by omega)
      ⟨Nat.sub_pos_of_lt hij, hshift i j hij.le h⟩
  obtain ⟨d, hd, hdd⟩ := hfam m hne
  have hdnull : ∀ i z, ¬ LoopHomotopic (d i).toFun fun _ => z := fun i =>
    (hd i).not_null (hnull i)
  have hiso : ∀ i j : Fin m, IsotopicB (d i).range (d j).range → i = j := by
    intro i j h
    by_contra hij
    have h' : (x i).IsHomotopicTo (x j) := ((hd i).symm.trans
      (exists_sign_loopHomotopic_of_isotopicB (d i).contMDiff_toFun.continuous (d i).periodic
        (d i).injective_mod (d j).contMDiff_toFun.continuous (d j).periodic (d j).injective_mod
        h)).trans (hd j)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    exacts [hne i j hlt h', hne j i hgt h'.symm]
  -- the members are essential
  have hdess : ∀ i : Fin m, IsEssentialCurve (d i).range := by
    intro i
    obtain ⟨K, -, -, hK⟩ := Canon.SimpleClosedCurve.ambientIsotopic_iUnion_of_isHomotopicTo o
      (x := fun _ : Fin 1 => x i) (y := fun _ => d i)
      (fun k l h => absurd (Subsingleton.elim k l) h)
      (fun _ => hnull i) (fun k l h => absurd (Subsingleton.elim k l) h) fun _ => (hd i).symm
    simp only [iUnion_const] at hK
    rw [← hK, ← hx i, hT, range_comp]
    exact (((hess.image (ψ ^ (i : ℕ))).image (G i 1)).image (K 1))
  refine ⟨range fun i => (d i).range, ⟨⟨_, ⟨0, hm⟩, rfl⟩, finite_range _,
    forall_mem_range.2 hdess, ?_⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne'
    exact ⟨hdd fun e => hne' (congrArg (fun k => (d k).range) e),
      fun h => hne' (congrArg (fun k => (d k).range) (hiso i j h))⟩
  -- the image of the union
  obtain ⟨y, K, hK, k0, hy⟩ := exists_smooth_family U
    (C := fun i => ψ '' (d i).range)
    (fun i => (isSimpleClosedCurve_image_homeomorph ψ _).2 (hdess i).1)
    fun i j h => (disjoint_image_iff ψ.injective).2 (hdd h)
  have hψd : ∀ i, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      LoopHomotopic (ψ ∘ (d i).toFun) fun t => (y i).toFun (ε * t) := fun i =>
    exists_sign_loopHomotopic_of_image_eq hK k0 (ψ.continuous.comp (d i).contMDiff_toFun.continuous)
      (fun t => congrArg ψ ((d i).periodic t))
      (fun s t e => (d i).injective_mod s t (ψ.injective e))
      (by rw [range_comp]; exact hy i)
  let nx : Fin m → Fin m := fun i => ⟨((i : ℕ) + 1) % m, Nat.mod_lt _ hm⟩
  have hnx : Bijective nx := (Finite.injective_iff_bijective).1 fun i j h => by
    have h' : ((i : ℕ) + 1) % m = ((j : ℕ) + 1) % m := congrArg Fin.val h
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' 1 h') i.2 j.2)
  have hyd : ∀ i, (y i).IsHomotopicTo (d (nx i)) := by
    intro i
    have h1 : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        LoopHomotopic (ψ ∘ (d i).toFun) fun t => T ((i : ℕ) + 1) (ε * t) := by
      obtain ⟨ε, hε, h⟩ := exists_sign_loopHomotopic_trans (hd i) (hxT i)
      refine ⟨ε, hε, ?_⟩
      rw [hTsucc]
      exact h.comp ψ.continuous
    refine exists_sign_loopHomotopic_trans (exists_sign_loopHomotopic_trans
      (exists_sign_loopHomotopic_trans (exists_sign_loopHomotopic_symm (hψd i)) h1)
      (hTx ((i : ℕ) + 1))) ?_
    rcases Nat.lt_or_eq_of_le (show (i : ℕ) + 1 ≤ m from i.2) with hlt | heq
    · have e : (nx i : ℕ) = (i : ℕ) + 1 := Nat.mod_eq_of_lt hlt
      rw [← e]
      exact (hd (nx i)).symm
    · have e : (nx i : ℕ) = 0 := by simp [nx, heq]
      rw [heq]
      refine exists_sign_loopHomotopic_trans hper.symm ?_
      rw [← e]
      exact (hd (nx i)).symm
  have hyy : Pairwise fun i j => Disjoint (y i).range (y j).range := fun i j h => by
    simp only [← hy]
    exact (disjoint_image_iff (K 1).injective).2 ((disjoint_image_iff ψ.injective).2 (hdd h))
  have hY := Canon.SimpleClosedCurve.ambientIsotopic_iUnion_of_isHomotopicTo o hyy
    (fun i => (hyd i).not_null (hdnull _)) (y := fun i => d (nx i))
    (fun i j h => hdd fun e => h (hnx.1 e)) hyd
  rw [hnx.2.iUnion_comp fun i => (d i).range] at hY
  rw [sUnion_range]
  refine IsotopicB.of_ambientIsotopic (Knot.AmbientIsotopic.trans ⟨K, hK, k0, ?_⟩ hY)
  simp only [image_iUnion, hy]

/-- **An orbit of curves off the first gives a preserved multicurve.** -/
theorem IsPuncturedSurface.exists_isEssentialMulticurve_of_orbit {S Sbar : Type}
    [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
    (hS : IsPuncturedSurface ι g n) (ψ : S ≃ₜ S) {γ : ℝ → S}
    (hγ : Continuous γ) (hγp : Periodic γ 1) (hγi : ∀ s t, γ s = γ t → ∃ m : ℤ, t = s + m)
    (hess : IsEssentialCurve (range γ))
    (hoff : ∀ k, 0 < k → ∃ χ : ℝ → S,
      LoopHomotopic (⇑(ψ ^ k) ∘ γ) χ ∧ Disjoint (range χ) (range γ)) :
    ∃ 𝒞 : Set (Set S), IsEssentialMulticurve 𝒞 ∧ IsotopicB (ψ '' ⋃₀ 𝒞) (⋃₀ 𝒞) := by
  have hType := hS.isOfType
  obtain ⟨hbar, hι, -, -⟩ := hS
  obtain ⟨h⟩ := hbar.nonempty_homeomorph_standard
  have : CompactSpace Sbar := hbar.compactSpace
  have : CompactSpace (standard g) := h.compactSpace
  let U : TopologicalSpace.Opens (standard g) :=
    ⟨range (h ∘ ι), (h.isOpenEmbedding.comp hι).isOpen_range⟩
  let e : S ≃ₜ U := (h.isOpenEmbedding.comp hι).toHomeomorph
  have hU : IsOfType U g 0 n := hType.of_homeomorph e
  have : ConnectedSpace U := hU.connectedSpace
  let o := (standardOrientation g).restrictOpens U
  obtain ⟨B, hB⟩ := hU.exists_card_le o
  obtain ⟨𝒞, h𝒞, hiso⟩ := exists_isEssentialMulticurve_of_orbit_opens o.toOther B hB
    ((e.symm.trans ψ).trans e) (γ := e ∘ γ) (e.continuous.comp hγ) (hγp.comp e)
    (fun s t he => hγi s t (e.injective he)) (range_comp e γ ▸ hess.image e) fun k hk => by
      obtain ⟨χ, hχ, hd⟩ := hoff k hk
      refine ⟨e ∘ χ, ?_,
        by rw [range_comp, range_comp]; exact (disjoint_image_iff e.injective).2 hd⟩
      have hpow : ∀ (k : ℕ) y, (((e.symm.trans ψ).trans e : U ≃ₜ U) ^ k) (e y) = e ((ψ ^ k) y) :=
        fun k => by
        induction k with
        | zero => intro y; simp
        | succ k ih => intro y; simp [pow_succ, ih]
      simpa [comp_def, hpow] using hχ.comp e.continuous
  refine ⟨(fun C => e.symm '' C) '' 𝒞, ⟨h𝒞.1.image _, h𝒞.2.1.image _, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨C, hC, rfl⟩
    exact (h𝒞.2.2.1 C hC).image e.symm
  · rintro _ ⟨C, hC, rfl⟩ _ ⟨D, hD, rfl⟩ hne
    obtain ⟨hd, hn'⟩ := h𝒞.2.2.2 hC hD fun e' => hne (congrArg _ e')
    exact ⟨(disjoint_image_iff e.symm.injective).2 hd, fun h' => hn' (by
      simpa [image_image] using h'.image e)⟩
  · have := hiso.image e.symm
    rw [sUnion_image, ← image_iUnion₂, ← sUnion_eq_biUnion, ← image_comp]
    rw [← image_comp] at this
    convert this using 2
    simp

end Surface
