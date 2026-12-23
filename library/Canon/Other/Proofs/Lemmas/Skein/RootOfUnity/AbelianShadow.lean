import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.LoopLinking
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Abelian.Eigen
import Canon.Other.Proofs.Lemmas.Skein.ParallelCopies.OpensStraight
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.AbelianLimit
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.CentralShadow
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.Root
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.Shadow

/-!
# The abelian shadows of the values beside a link

The renormalised value beside a link in space, coloured by typical modules with parameters that
are not integers, has the abelian shadow whose values at the meridians are `exp (π i α)`: a knot
threaded with `T_N` beside any link in the complement is deleted with minus the sum of the product
of these values to the linking numbers and its inverse.

## Main result

* `Canon.Skein.hasShadow_abelianCharacter_linkValue`
-/

noncomputable section

open Filter Complex Polynomial
open scoped Manifold ContDiff Real Topology

namespace Canon.Skein

open SpaceBracket FrameParity WritheForm UnrolledWeightModule

/-- The root of the shadows is `iᴺ q^(1/2)`. -/
lemma coe_shadowRoot_div_halfQ (N : ℕ) :
    ((shadowRoot N * (halfQ N)⁻¹ : ℂˣ) : ℂ) = I ^ N := by
  have h : (shadowRoot N * (halfQ N)⁻¹ : ℂˣ) = Units.mk0 (I ^ N) (pow_ne_zero _ I_ne_zero) := by
    refine mul_inv_eq_iff_eq_mul.2 (Units.ext ?_)
    simp only [Units.val_mul, halfQ, Units.val_mk0, coe_shadowRoot, qPow]
    congr 2
    ring
  rw [h, Units.val_mk0]

/-- Threading the last component of a union with a knot is the sum over the numbers of copies of
the knot, weighted by the coefficients. -/
lemma threadBeside_eq_sum_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] {o : ManifoldOrientation I M} {R : Type*} [CommRing R] [Nontrivial R] {A : Rˣ}
    (T : Polynomial R) (L K : FramedLink I M) (hd : Disjoint L.image K.image)
    (hK : K.numComponents = 1) {C : ℕ → FramedLink I M}
    (hC : ∀ j ∈ Finset.range (T.natDegree + 1), (L.union K hd).IsParallelCopies
      (Fin.append (fun _ => 1) fun _ => j) (C j)) :
    SkeinModule.threadBeside o A T L K hd =
      ∑ j ∈ Finset.range (T.natDegree + 1), T.coeff j • SkeinModule.mk o R A (C j) := by
  classical
  let k₀ : Fin K.numComponents := ⟨0, by omega⟩
  have hk : ∀ k, k = k₀ := fun k => Fin.ext (show k.1 = 0 by omega)
  have hi : ∀ i ∈ Fintype.piFinset fun c : Fin (L.numComponents + K.numComponents)
      => (Fin.append (fun _ => (X : Polynomial R)) (fun _ => T) c).support,
      (i (Fin.natAdd _ k₀) ∈ T.support) ∧
        i = Fin.append (fun _ => 1) fun _ => i (Fin.natAdd _ k₀) := fun i hi => by
    have h := Fintype.mem_piFinset.1 hi
    refine ⟨by simpa only [Fin.append_right] using h (Fin.natAdd _ k₀), funext fun c => ?_⟩
    induction c using Fin.addCases with
    | left c => simpa [Fin.append_left, Polynomial.support_X] using h (Fin.castAdd _ c)
    | right k => simp [hk k]
  have hmem : ∀ j ∈ T.support, Fin.append (fun _ => 1) (fun _ => j) ∈
      Fintype.piFinset fun c : Fin (L.numComponents + K.numComponents) =>
        (Fin.append (fun _ => (X : Polynomial R)) (fun _ => T) c).support := fun j hj => by
    refine Fintype.mem_piFinset.2 fun c => ?_
    induction c using Fin.addCases <;>
      simp [Fin.append_left, Fin.append_right, Polynomial.mem_support_iff.1 hj]
  have hrange : T.support ⊆ Finset.range (T.natDegree + 1) := fun j hj =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp j hj))
  refine ((SkeinModule.threadEach_eq_sum (K := L.union K hd) _
    (L := fun i => C (i (Fin.natAdd L.numComponents k₀))) fun i h => ?_).trans ?_).trans
    (Finset.sum_subset hrange fun j _ hj => by
      rw [Polynomial.notMem_support_iff.1 hj, zero_smul])
  · exact (congrArg (fun i => (L.union K hd).IsParallelCopies i (C _)) (hi i h).2).mpr
      (hC _ (hrange (hi i h).1))
  · refine Finset.sum_nbij' (fun i => i (Fin.natAdd L.numComponents k₀))
      (fun j => Fin.append (fun _ => 1) fun _ => j) (fun i h => (hi i h).1) hmem
      (fun i h => (hi i h).2.symm) (fun j _ => Fin.append_right _ _ _) fun i h => ?_
    refine congrArg (· • _) ?_
    change ∏ c : Fin (L.numComponents + K.numComponents), _ = _
    rw [Fin.prod_univ_add]
    conv_lhs => rw [(hi i h).2]
    simp [Fin.append_left, Fin.append_right, hk, hK]

variable {P : SpatialFramedLink} {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
  (hU : Disjoint P.toFramedLink.image (U : Set (EuclideanSpace ℝ (Fin 3))))

/-- The first components of the union with `P` are those of `P`. -/
lemma besideLink_castAdd (L : FramedLink (𝓡 3) U) (i : Fin P.numComponents) :
    (toSpatial (besideLink P.toFramedLink hU L)).curve (Fin.castAdd L.numComponents i) =
        P.curve i ∧
      (toSpatial (besideLink P.toFramedLink hU L)).framing (Fin.castAdd L.numComponents i) =
        P.framing i :=
  ⟨congrArg (fun (b : ℝ → TangentBundle (𝓡 3) E3) t => (b t).proj) (Fin.append_left _ _ i),
    funext fun t => congrArg (fun v : TangentBundle (𝓡 3) E3 => (show E3 from v.2))
      (congrFun (Fin.append_left P.toFramedLink.band L.mapVal.band i) t)⟩

/-- The other components of the union with `P` are those of the link in `U`. -/
lemma besideLink_natAdd (L : FramedLink (𝓡 3) U) (i : Fin L.numComponents) :
    (toSpatial (besideLink P.toFramedLink hU L)).curve (Fin.natAdd P.numComponents i) =
        (toSpatial L.mapVal).curve i ∧
      (toSpatial (besideLink P.toFramedLink hU L)).framing (Fin.natAdd P.numComponents i) =
        (toSpatial L.mapVal).framing i :=
  ⟨congrArg (fun (b : ℝ → TangentBundle (𝓡 3) E3) t => (b t).proj) (Fin.append_right _ _ i),
    funext fun t => congrArg (fun v : TangentBundle (𝓡 3) E3 => (show E3 from v.2))
      (congrFun (Fin.append_right P.toFramedLink.band L.mapVal.band i) t)⟩

/-- Parallels in `U` of a link, beside `P`, are the parallels of the union with `P` in which the
components of `P` occur once. -/
lemma exists_parallels_besideLink (L L' : FramedLink (𝓡 3) U) {ε : ℝ}
    (q : Fin L.numComponents → ℕ) (e : (Σ i, Fin (q i)) ≃ Fin L'.numComponents)
    (hc : ∀ p, (toSpatial L'.mapVal).curve (e p) =
      parallelCurve (toSpatial L.mapVal).curve (toSpatial L.mapVal).framing ε p)
    (hf : ∀ p, (toSpatial L'.mapVal).framing (e p) = (toSpatial L.mapVal).framing p.1)
    {n : Fin (P.numComponents + L.numComponents) → ℕ} (hn : ∀ i, n (Fin.castAdd _ i) = 1)
    (hn' : ∀ i, n (Fin.natAdd _ i) = q i) {κ : Type} (k₀ : κ) (f : Fin P.numComponents → κ) :
    ∃ E : (Σ i, Fin (n i)) ≃ Fin (besideLink P.toFramedLink hU L').numComponents,
      (∀ p, (toSpatial (besideLink P.toFramedLink hU L')).curve (E p) =
        parallelCurve (toSpatial (besideLink P.toFramedLink hU L)).curve
          (toSpatial (besideLink P.toFramedLink hU L)).framing ε p) ∧
      (∀ p, (toSpatial (besideLink P.toFramedLink hU L')).framing (E p) =
        (toSpatial (besideLink P.toFramedLink hU L)).framing p.1) ∧
      (fun b => besideColouring k₀ P.toFramedLink f hU L (E.symm b).1) =
        besideColouring k₀ P.toFramedLink f hU L' := by
  let h : Fin (P.numComponents + L'.numComponents) → Σ i, Fin (n i) := Fin.addCases
    (fun i => ⟨Fin.castAdd _ i, ⟨0, by rw [hn]; exact Nat.one_pos⟩⟩)
    fun b => ⟨Fin.natAdd _ (e.symm b).1, Fin.cast (hn' _).symm (e.symm b).2⟩
  have hl : ∀ i, h (Fin.castAdd _ i) = ⟨Fin.castAdd _ i, ⟨0, by rw [hn]; exact Nat.one_pos⟩⟩ :=
    fun i => Fin.addCases_left i
  have hr : ∀ b, h (Fin.natAdd _ b) =
      ⟨Fin.natAdd _ (e.symm b).1, Fin.cast (hn' _).symm (e.symm b).2⟩ :=
    fun b => Fin.addCases_right b
  have hh : Function.Bijective h := by
    refine ⟨fun x y hxy => ?_, fun p => ?_⟩
    · induction x using Fin.addCases <;> induction y using Fin.addCases <;>
        simp only [hl, hr] at hxy
      · exact congrArg _ (Fin.castAdd_injective _ _ (congrArg Sigma.fst hxy))
      · have h' := congrArg (fun p : Σ i, Fin (n i) => (p.1 : ℕ)) hxy
        simp at h'
        omega
      · have h' := congrArg (fun p : Σ i, Fin (n i) => (p.1 : ℕ)) hxy
        simp at h'
        omega
      · rename_i a b
        obtain ⟨h₁, h₂⟩ := Sigma.ext_iff.1 hxy
        refine congrArg _ (e.symm.injective ?_)
        revert h₁ h₂
        generalize e.symm a = p
        generalize e.symm b = p'
        obtain ⟨i, k⟩ := p
        obtain ⟨i', k'⟩ := p'
        intro h₁ h₂
        obtain rfl : i = i' := Fin.natAdd_injective _ _ h₁
        simpa [Fin.ext_iff] using h₂
    · obtain ⟨c, k⟩ := p
      induction c using Fin.addCases with
      | left i =>
        refine ⟨Fin.castAdd _ i, (hl i).trans ?_⟩
        have := k.isLt
        simp only [hn] at this
        exact congrArg (Sigma.mk (β := fun i => Fin (n i)) _) (Fin.ext (by simp; omega))
      | right i =>
        refine ⟨Fin.natAdd _ (e ⟨i, Fin.cast (hn' i) k⟩), (hr _).trans ?_⟩
        rw [e.symm_apply_apply]
        rfl
  let E : (Σ i, Fin (n i)) ≃ Fin (P.numComponents + L'.numComponents) :=
    (Equiv.ofBijective h hh).symm
  have hE : ∀ p, h (E p) = p := Equiv.ofBijective_apply_symm_apply h hh
  suffices H : ∀ b : Fin (P.numComponents + L'.numComponents),
      ((toSpatial (besideLink P.toFramedLink hU L')).curve b =
        parallelCurve (toSpatial (besideLink P.toFramedLink hU L)).curve
          (toSpatial (besideLink P.toFramedLink hU L)).framing ε (h b)) ∧
      ((toSpatial (besideLink P.toFramedLink hU L')).framing b =
        (toSpatial (besideLink P.toFramedLink hU L)).framing (h b).1) ∧
      besideColouring k₀ P.toFramedLink f hU L (h b).1 =
        besideColouring k₀ P.toFramedLink f hU L' b by
    refine ⟨E, fun p => ?_, fun p => ?_, funext fun b => ?_⟩
    · exact (H (E p)).1.trans (congrArg _ (hE p))
    · exact (H (E p)).2.1.trans (congrArg (fun p : Σ i, Fin (n i) =>
        (toSpatial (besideLink P.toFramedLink hU L)).framing p.1) (hE p))
    · exact (H b).2.2
  intro b
  induction b using Fin.addCases with
  | left i =>
    rw [hl]
    refine ⟨((besideLink_castAdd hU L' i).1).trans (funext fun t => ?_),
      ((besideLink_castAdd hU L' i).2).trans (besideLink_castAdd hU L i).2.symm,
      (Fin.append_left _ _ i).trans (Fin.append_left _ _ i).symm⟩
    refine Eq.trans ?_ (congrArg₂ (fun (u v : ℝ → E3) => u t + (-((0 : ℕ) : ℝ) * ε) • v t)
      (besideLink_castAdd hU L i).1 (besideLink_castAdd hU L i).2).symm
    simp
  | right b =>
    rw [hr]
    have h₁ := hc (e.symm b)
    have h₂ := hf (e.symm b)
    rw [e.apply_symm_apply] at h₁ h₂
    refine ⟨((besideLink_natAdd hU L' b).1.trans h₁).trans (funext fun t => ?_),
      ((besideLink_natAdd hU L' b).2.trans h₂).trans (besideLink_natAdd hU L _).2.symm,
      ?_⟩
    · exact (congrArg₂ (fun (u v : ℝ → E3) => u t + (-(((e.symm b).2 : ℕ) : ℝ) * ε) • v t)
        (besideLink_natAdd hU L _).1 (besideLink_natAdd hU L _).2).symm
    · exact (Fin.append_right f (fun _ => k₀) _).trans
        (Fin.append_right f (fun _ : Fin L'.numComponents => k₀) b).symm

/-- **The shadow of the values beside a link.** With parameters that are not integers a linear
form that takes a link in the complement to its value beside `P` has the abelian shadow of the
values `exp (π i α)` at the meridians. -/
theorem hasShadow_abelianCharacter_linkValue {N : ℕ} (hN : Odd N) [N.AtLeastTwo]
    (P : SpatialFramedLink) (hP : IsOpen P.toLink.complement) (hpos : 0 < P.numComponents)
    (x : (⟨P.toLink.complement, hP⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))))
    (γ : Fin P.numComponents → ℂ) (φ : SkeinModule ((standardOrientation 3).restrict
      (⟨P.toLink.complement, hP⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))))
      ℂ (shadowRoot N) →ₗ[ℂ] ℂ)
    (hφ : ∀ L, φ (SkeinModule.mk _ ℂ _ L) =
      UnrolledWeightModule.linkValue N γ (shadowRoot N * (halfQ N)⁻¹)
        (toSpatial (besideLink P.toFramedLink (disjoint_image_toFramedLink P _ subset_rfl) L))
        (besideColouring (Sum.inr ()) P.toFramedLink (fun i => Sum.inl i)
          (disjoint_image_toFramedLink P _ subset_rfl) L))
    (hγ : ∀ i, ∀ n : ℤ, γ i ≠ n) :
    HasShadow N (x₀ := x) (P.toLink.abelianCharacter (fun i => meridianValue (γ i)) x) φ := by
  classical
  intro L K hd hK g hg
  let k₀ : Fin K.numComponents := ⟨0, by omega⟩
  set hU := disjoint_image_toFramedLink P
    (⟨P.toLink.complement, hP⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) subset_rfl
  let M := L.union K hd
  let c : Fin M.numComponents := Fin.natAdd L.numComponents k₀
  let F := toSpatial (besideLink P.toFramedLink hU M)
  let K' : Fin (P.numComponents + M.numComponents) := Fin.natAdd P.numComponents c
  let χ : Fin (P.numComponents + M.numComponents) → Fin P.numComponents ⊕ Unit :=
    besideColouring (Sum.inr ()) P.toFramedLink (fun i => Sum.inl i) hU M
  let q : ℕ → Fin M.numComponents → ℕ := fun j => Fin.append (fun _ => 1) fun _ => j
  let T : Polynomial ℂ := Chebyshev.C ℂ (N : ℤ)
  obtain ⟨ε, hev, hcopies⟩ := ((eventually_linkValue_chebyshev_eigen (F := F) (α := γ)
    χ (K := K') (i₀ := Fin.castAdd _ ⟨0, hpos⟩)
    (a := ⟨0, hpos⟩) hN (coe_shadowRoot_div_halfQ N) (Fin.append_right _ _ _)
    (Fin.append_left _ _ _) (Or.inl (hγ _))).and
    ((Finset.range (T.natDegree + 1)).eventually_all.2 fun j _ =>
      M.eventually_exists_parallel_copies_opens (q j))).exists
  choose C e hC hc hf using hcopies
  have hn : ∀ j i, parallelCount K' j (Fin.castAdd _ i) = 1 := fun j i =>
    if_neg fun h => by
      have := congrArg Fin.val h
      change (i : ℕ) = P.numComponents + (c : ℕ) at this
      omega
  have hn' : ∀ j i, parallelCount K' j (Fin.natAdd _ i) = q j i := fun j i => by
    change Fin (L.numComponents + K.numComponents) at i
    induction i using Fin.addCases with
    | left i =>
      rw [show q j _ = 1 from Fin.append_left _ _ i]
      exact if_neg fun h => by
        have := congrArg Fin.val h
        change (P.numComponents + (i : ℕ)) = P.numComponents + (L.numComponents + 0) at this
        omega
    | right i =>
      rw [show q j _ = j from Fin.append_right _ _ i]
      exact if_pos (Fin.ext (show P.numComponents + (L.numComponents + (i : ℕ)) =
        P.numComponents + (L.numComponents + 0) by omega))
  choose E hEc hEf hEχ using fun j (hj : j ∈ Finset.range (T.natDegree + 1)) =>
    exists_parallels_besideLink hU M (C j hj) (q j) (e j hj) (hc j hj) (hf j hj) (hn j) (hn' j)
      (Sum.inr ()) (fun i => (Sum.inl i : Fin P.numComponents ⊕ Unit))
  -- the copies of the knot
  let C' : ℕ → FramedLink (𝓡 3) _ := fun j =>
    if h : j ∈ Finset.range (T.natDegree + 1) then C j h else L
  have hC' : ∀ j ∈ Finset.range (T.natDegree + 1), M.IsParallelCopies (q j) (C' j) :=
    fun j hj => by simpa only [C', dif_pos hj] using hC j hj
  have hsum := hev (fun j => φ (SkeinModule.mk _ ℂ (shadowRoot N) (C' j))) fun j hj => by
    refine ⟨toSpatial (besideLink P.toFramedLink hU (C j hj)), E j hj, hEc j hj, hEf j hj, ?_⟩
    show φ (SkeinModule.mk _ ℂ _ (C' j)) = _
    rw [show C' j = C j hj from dif_pos hj]
    exact (hφ _).trans (congrArg _ (hEχ j hj).symm)
  -- without copies the knot is not there
  have hnone : SkeinModule.mk ((standardOrientation 3).restrict
        (⟨P.toLink.complement, hP⟩ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))))
        ℂ (shadowRoot N) (C' 0) = SkeinModule.mk _ ℂ _ L := by
    rw [← SkeinModule.threadBeside_one L K hd,
      threadBeside_eq_sum_range 1 L K hd hK (C := C') fun j hj => hC' j (by
        rw [natDegree_one, zero_add, Finset.range_one, Finset.mem_singleton] at hj
        rw [hj]
        exact Finset.mem_range.2 (Nat.succ_pos _))]
    simp
  rw [threadBeside_eq_sum_range T L K hd hK hC', map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [hsum, hnone]
  -- the meridian values
  have hcK : F.curve K' = fun u => ((K.curve k₀ u : _) : E3) :=
    (besideLink_natAdd hU M c).1.trans (funext fun u => congrArg
      (fun v : TangentBundle (𝓡 3) (⟨P.toLink.complement, hP⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) => (v.proj : EuclideanSpace ℝ (Fin 3)))
      (congrFun (Fin.append_right L.band K.band k₀) u :))
  have hne : ∀ i, K' ≠ Fin.castAdd _ i := fun i h => by
    have := congrArg Fin.val h
    change P.numComponents + (c : ℕ) = (i : ℕ) at this
    omega
  have hloops : ∀ i, AreDisjointLoops
      (fun u => (((id ∘ K.curve k₀) u : _) : EuclideanSpace ℝ (Fin 3)))
      (P.toLink.curve i) := fun i => by
    have h := F.toLink.areDisjointLoops (hne i)
    exact (congrArg₂ AreDisjointLoops hcK (besideLink_castAdd hU M i).1).mp h
  rw [Link.abelianCharacter_of_loopRepresents _ hg hloops]
  have hX : ∏ i ∈ Finset.univ.erase K',
      UnrolledWeightModule.meridianValue γ (χ i) ^ F.linkingMatrix i K' =
        ((∏ i, meridianValue (γ i) ^ Canon.linkingNumber (hloops i) : ℂˣ) : ℂ) := by
    refine (Finset.prod_erase _ ?_).trans ?_
    · rw [show χ K' = Sum.inr () from Fin.append_right _ _ _]
      exact one_zpow _
    rw [Units.coe_prod]
    refine (Fin.prod_univ_add _).trans (((congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_)
      (Finset.prod_eq_one fun i _ => ?_))).trans (mul_one _))
    · rw [show χ (Fin.castAdd _ i) = Sum.inl i from Fin.append_left _ _ i,
          Units.val_zpow_eq_zpow_val]
      refine congrArg (fun z : ℤ => exp (π * Complex.I * γ i) ^ z) ?_
      refine (dif_neg (hne i).symm).trans (Eq.trans ?_ (linkingNumber_comm (hloops i)))
      exact congrArg round (congrArg₂ gaussLinkingIntegral (besideLink_castAdd hU M i).1 hcK)
    · rw [show χ (Fin.natAdd _ i) = Sum.inr () from Fin.append_right _ _ i]
      exact one_zpow _
  exact congrArg (fun z : ℂ => -(z + z⁻¹) * φ (SkeinModule.mk _ ℂ _ L)) hX

end Canon.Skein

end
