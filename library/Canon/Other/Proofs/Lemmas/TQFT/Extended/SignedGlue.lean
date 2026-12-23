import Canon.Other.Proofs.TQFT.Extended.Diffeomorphism
import Canon.Other.Proofs.TQFT.Extended.Transport

/-!
# Assembling and comparing signed maps

Signed maps may be changed off their source, glued along two open sets and crossed with the line,
and a glued submanifold agrees with its parts.
Two submanifolds receiving signed maps from one submanifold agree where the maps coincide and
cover them.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Canon.SignedSubmanifold

variable {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] {ε : Type*} [InvolutiveNeg ε] {d : ℕ}
  {M : SignedSubmanifold ε d V} {N N' : SignedSubmanifold ε d V'} {f f' : V → V'}

/-- Being a signed map only depends on the values on the source. -/
theorem IsSignedMap.congr (hf : IsSignedMap f M N) (h : EqOn f' f M.carrier) :
    IsSignedMap f' M N := by
  refine ⟨hf.1.congr h.symm, hf.2.1.congr h, fun p v a hv => ?_⟩
  have hp := (M.isTangentFrame hv).1
  rw [fderivWithin_congr' h hp, h hp]
  exact hf.2.2 p v a hv

/-- Two submanifolds receiving signed maps from one agree on an open set in which both are covered
by the points where the two maps coincide near by. -/
theorem agreeOn_of_isSignedMap (hf : IsSignedMap f M N) (hf' : IsSignedMap f' M N') {U : Set V'}
    (hU : IsOpen U)
    (hN : ∀ q ∈ U, q ∈ N.carrier → ∃ p ∈ M.carrier, f p = q ∧ f =ᶠ[𝓝[M.carrier] p] f')
    (hN' : ∀ q ∈ U, q ∈ N'.carrier → ∃ p ∈ M.carrier, f' p = q ∧ f =ᶠ[𝓝[M.carrier] p] f') :
    AgreeOn U N N' := by
  have hval : ∀ {p}, p ∈ M.carrier → f =ᶠ[𝓝[M.carrier] p] f' → f p = f' p := fun hp h =>
    h.self_of_nhdsWithin hp
  refine agreeOn_of_hasSign hU (fun q hq => ⟨fun h => ?_, fun h => ?_⟩) fun q hq hqN => ?_
  · obtain ⟨p, hp, rfl, he⟩ := hN q hq h
    exact hval hp he ▸ hf'.1 hp
  · obtain ⟨p, hp, rfl, he⟩ := hN' q hq h
    exact (hval hp he).symm ▸ hf.1 hp
  · obtain ⟨p, hp, rfl, he⟩ := hN q hq hqN
    obtain ⟨v, a, hv⟩ := M.exists_hasSign hp
    refine ⟨_, a, hf.2.2 p v a hv, ?_⟩
    rw [he.fderivWithin_eq (hval hp he), hval hp he]
    exact hf'.2.2 p v a hv

/-- Two signed maps which coincide where two open pieces of the source overlap glue to a signed
map, if the pieces go into pieces of the target. -/
theorem IsSignedMap.piecewise {P A B : SignedSubmanifold ε d V}
    {P' A' B' : SignedSubmanifold ε d V'} {U W : Set V} {U' W' : Set V'} (hU : IsOpen U)
    (hW : IsOpen W) (hcov : ∀ q ∈ P.carrier, q ∈ U ∨ q ∈ W)
    (hA : AgreeOn U P A) (hB : AgreeOn W P B) (hA' : AgreeOn U' P' A') (hB' : AgreeOn W' P' B')
    (hf : IsSignedMap f A A') (hg : IsSignedMap f' B B')
    (hfU : MapsTo f (P.carrier ∩ U) U') (hgW : MapsTo f' (P.carrier ∩ W) W')
    (heq : EqOn f f' (P.carrier ∩ (U ∩ W))) [∀ q, Decidable (q ∈ U)] :
    IsSignedMap (fun q => if q ∈ U then f q else f' q) P P' := by
  have heW : ∀ q ∈ P.carrier, q ∈ W → (if q ∈ U then f q else f' q) = f' q := fun q hq hqW => by
    split_ifs with h
    · exact heq ⟨hq, h, hqW⟩
    · rfl
  refine .of_local (fun q hq => ?_) fun p hp => ?_
  · by_cases h : q ∈ U
    · simp only [h, if_true]
      exact (hA' _ (hfU ⟨hq, h⟩)).1.2 (hf.1 ((hA q h).1.1 hq))
    · have hqW := (hcov q hq).resolve_left h
      simp only [h, if_false]
      exact (hB' _ (hgW ⟨hq, hqW⟩)).1.2 (hg.1 ((hB q hqW).1.1 hq))
  rcases hcov p hp with h | h
  · refine ⟨A, A', f, hf, ?_, fun v a hv => ?_⟩
    · filter_upwards [hU.mem_nhds h] with q hq
      exact ⟨(hA q hq).1, (hA q hq).2, fun _ => if_pos hq⟩
    · simp only [h, if_true] at hv ⊢
      exact ((hA' _ (hfU ⟨hp, h⟩)).2 v a).2 hv
  · refine ⟨B, B', f', hg, ?_, fun v a hv => ?_⟩
    · filter_upwards [hW.mem_nhds h] with q hq
      exact ⟨(hB q hq).1, (hB q hq).2, fun hqP => heW q hqP hq⟩
    · simp only [heW p hp h] at hv ⊢
      exact ((hB' _ (hgW ⟨hp, h⟩)).2 v a).2 hv

/-- A signed map crossed with the identity of the line is a signed map of cylinders. -/
theorem IsSignedMap.cylinder (hf : IsSignedMap f M N) :
    IsSignedMap (Prod.map id f) M.cylinder N.cylinder := by
  have hmaps : MapsTo (Prod.map (id : ℝ → ℝ) f) M.cylinder.carrier N.cylinder.carrier :=
    fun q hq => ⟨trivial, hf.1 hq.2⟩
  have hsmooth : ContDiffOn ℝ ∞ (Prod.map (id : ℝ → ℝ) f) M.cylinder.carrier :=
    contDiff_fst.contDiffOn.prodMk (hf.2.1.comp contDiff_snd.contDiffOn fun q hq => hq.2)
  refine ⟨hmaps, hsmooth, ?_⟩
  rintro q w a ⟨hw, v, b, A, hv, rfl, hA⟩
  have hp := (M.isTangentFrame hv).1
  have hd : HasFDerivWithinAt (Prod.map (id : ℝ → ℝ) f)
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderivWithin ℝ f M.carrier q.2))
      (univ ×ˢ M.carrier) q :=
    (hasFDerivAt_id q.1).hasFDerivWithinAt.prodMap q
      ((hf.differentiableWithinAt hp).hasFDerivWithinAt.mono (Set.snd_image_prod_subset _ _))
  have hframe : fderivWithin ℝ (Prod.map (id : ℝ → ℝ) f) M.cylinder.carrier q ∘
      frameComb A (cylinderFrame v) =
        frameComb A (cylinderFrame (fderivWithin ℝ f M.carrier q.2 ∘ v)) := by
    have h0 : fderivWithin ℝ (Prod.map (id : ℝ → ℝ) f) M.cylinder.carrier q ∘ cylinderFrame v =
        cylinderFrame (fderivWithin ℝ f M.carrier q.2 ∘ v) := by
      funext i
      have hi : cylinderFrame v i ∈
          Submodule.span ℝ (tangentConeAt ℝ ((univ : Set ℝ) ×ˢ M.carrier) q) :=
        ((M.isTangentFrame hv).cylinder q.1).2.2 i
      refine (HasFDerivWithinAt.fderivWithin_apply hd hi).trans ?_
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [cylinderFrame]
    rw [← h0]
    exact map_frameComb (fderivWithin ℝ (Prod.map (id : ℝ → ℝ) f)
      M.cylinder.carrier q).toLinearMap A _
  rw [hframe]
  have hv' := hf.2.2 _ v b hv
  have hdet : A.det ≠ 0 := by
    rcases hA with ⟨h, -⟩ | ⟨h, -⟩
    exacts [h.ne', h.ne]
  have hc := (N.isTangentFrame hv').cylinder q.1
  exact ⟨⟨hc.1, linearIndependent_frameComb hc.2.1 hdet,
    fun i => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hc.2.2 j)⟩,
    _, b, A, hv', rfl, hA⟩

/-- Over the first open set a glued submanifold is the first of its two parts. -/
theorem agreeOn_glue_left {A B : SignedSubmanifold ε d V} {U U' : Set V} (hU : IsOpen U)
    (hU' : IsOpen U') (h : AgreeOn (U ∩ U') A B) : AgreeOn U (glue A B hU hU' h) A := fun q hq =>
  ⟨⟨fun hm => hm.elim And.left fun hm => (h q ⟨hq, hm.2⟩).1.2 hm.1, fun hm => Or.inl ⟨hm, hq⟩⟩,
    fun v a => ⟨fun hm => hm.elim And.right fun hm => ((h q ⟨hq, hm.1⟩).2 v a).2 hm.2,
      fun hm => Or.inl ⟨hq, hm⟩⟩⟩

/-- Over the second open set a glued submanifold is the second of its two parts. -/
theorem agreeOn_glue_right {A B : SignedSubmanifold ε d V} {U U' : Set V} (hU : IsOpen U)
    (hU' : IsOpen U') (h : AgreeOn (U ∩ U') A B) : AgreeOn U' (glue A B hU hU' h) B := fun q hq =>
  ⟨⟨fun hm => hm.elim (fun hm => (h q ⟨hm.2, hq⟩).1.1 hm.1) And.left, fun hm => Or.inr ⟨hm, hq⟩⟩,
    fun v a => ⟨fun hm => hm.elim (fun hm => ((h q ⟨hm.1, hq⟩).2 v a).1 hm.2) And.right,
      fun hm => Or.inr ⟨hq, hm⟩⟩⟩

end Canon.SignedSubmanifold
