import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar
import Canon.Other.Proofs.Lemmas.Skein.ClosedCrossing
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.ColouredValue
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.NormalForm
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.SpaceKnot
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.TrivialCircle

/-!
# Trivial circles and values of coloured links in space

A link with a trivial circle is isotopic to one in normal position whose circle is round, small,
vertically framed and has a shadow apart from the others. Its code is that of the rest with one
more circle, so a value read from coloured codes is multiplied by the factor of such a circle when
the ball of the circle has the colour of the unoriented components.

## Main result

* `Canon.Skein.SpaceBracket.IsDiagrammaticValue.eq_of_trivialCircle`
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff Topology Real

namespace Canon.Skein.SpaceBracket

open FrameParity WritheForm Closure

variable {κ : Type} {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
  {χ : E3 → κ} {k₀ : κ} {G : (L : FramedLink (𝓡 3) E3) → (Fin L.numComponents → κ) → W}
  {g : (D : LinkDiagram) → D.Colouring κ → W} {t : Rˣ} {a a' d : R}

/-- With one more component that has no visits, the colours of the components without visits are
those of the others and its own. -/
lemma map_unvisited_of_cons {n m : ℕ} {C : Type*} (v : C → Fin n × ℝ) (j : Fin n → Fin m)
    (hj : Injective j) (o : Fin m) (hjo : ∀ i, j i ≠ o) (hall : ∀ k, k = o ∨ k ∈ range j)
    (f : Fin m → κ) :
    (Link.unvisited fun x => (j (v x).1, (v x).2)).val.map f =
      f o ::ₘ (Link.unvisited v).val.map fun i => f (j i) := by
  have he : (Link.unvisited fun x => (j (v x).1, (v x).2)) =
      Finset.cons o ((Link.unvisited v).map ⟨j, hj⟩) (by simp [hjo]) := by
    ext k
    rw [Link.mem_unvisited, Finset.mem_cons]
    obtain rfl | ⟨i, rfl⟩ := hall k
    · exact iff_of_true (fun x => hjo _) (.inl rfl)
    · simp [hj.eq_iff, hjo, Link.mem_unvisited]
  rw [he, Finset.cons_val, Multiset.map_cons, Finset.map_val, Multiset.map_map]
  rfl

/-- If a link is another one with one more component, whose shadow is a simple closed curve apart
from the other shadows, then the code of the other with one more circle is its code, with the same
visits. -/
theorem isProjectionVia_addCircle {D : LinkDiagram} {L M : Link} (hg : L.IsGeneric)
    {strand : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ}
    (hvia : D.IsProjectionVia L strand)
    (j : Fin L.numComponents → Fin M.numComponents) (hj : Injective j)
    (c : Fin M.numComponents) (hc : ∀ i, j i ≠ c) (hall : ∀ k, k = c ∨ k ∈ range j)
    (hcurve : ∀ i, M.curve (j i) = L.curve i) (himm : ∀ t, deriv (M.shadow c) t ≠ 0)
    (hinj : ∀ s t, M.shadow c s = M.shadow c t → ∃ k : ℤ, t = s + k)
    (hdisj : ∀ i s t, L.shadow i s ≠ M.shadow c t) :
    M.IsGeneric ∧
      D.addCircle.IsProjectionVia M fun x => (j (strand x).1, (strand x).2) := by
  have hsh : ∀ i, M.shadow (j i) = L.shadow i := fun i =>
    funext fun t => by simp [Link.shadow, hcurve]
  have hone : ∀ p q : Fin M.numComponents × ℝ, p.1 = c → p.2 ∈ Ico (0 : ℝ) 1 →
      q.2 ∈ Ico (0 : ℝ) 1 → M.shadow p.1 p.2 = M.shadow q.1 q.2 → p = q := by
    rintro ⟨a, s⟩ ⟨k, t⟩ (ha : a = c) hs ht h
    subst ha
    rcases hall k with rfl | ⟨i, rfl⟩
    · obtain ⟨n, hn⟩ := hinj s t h
      obtain rfl := Link.sub_eq_zero_of_mem_Ico hs ht hn
      simp [hn]
    · exact absurd ((congrFun (hsh i) t).symm.trans h.symm) (hdisj i t s)
  have hmem : ∀ k, k ≠ c → ∃ i, j i = k := fun k hk => (hall k).resolve_left hk
  have hdp : ∀ i t, M.IsDoublePoint (j i, t) ↔ L.IsDoublePoint (i, t) := by
    refine fun i t => ⟨?_, fun ⟨q, hq, hne, he⟩ => ⟨(j q.1, q.2), hq,
      fun h => hne ⟨hj h.1, h.2⟩, by simpa [hsh] using he⟩⟩
    rintro ⟨⟨k, s⟩, hq, hne, he⟩
    rcases hall k with rfl | ⟨i', rfl⟩
    · exact absurd ((congrFun (hsh i) t).symm.trans he.symm) (hdisj i t s)
    · exact ⟨(i', s), hq, fun h => hne ⟨congrArg j h.1, h.2⟩, by simpa [hsh] using he⟩
  have hdc : ∀ t, ¬ M.IsDoublePoint (c, t) := by
    rintro t ⟨⟨k, s⟩, hq, hne, he⟩
    rcases hall k with rfl | ⟨i, rfl⟩
    · exact hne ⟨rfl, hinj s t he⟩
    · exact hdisj i s t ((congrFun (hsh i) s).symm.trans he)
  obtain ⟨hinj', hrange, hcross, hedge, hfree⟩ := hvia
  refine ⟨⟨fun k t => ?_, fun p q r hp hq hr hpq hpr => ?_, fun p q hp hq hne he => ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rcases hall k with rfl | ⟨i, rfl⟩
    · exact himm t
    · rw [hsh]; exact hg.immersed i t
  · by_cases h₁ : p.1 = c
    · exact .inl (hone p q h₁ hp hq hpq)
    by_cases h₂ : q.1 = c
    · exact .inl (hone q p h₂ hq hp hpq.symm).symm
    by_cases h₃ : r.1 = c
    · exact .inr (.inl (hone r p h₃ hr hp hpr.symm).symm)
    obtain ⟨a, s⟩ := p; obtain ⟨b, t⟩ := q; obtain ⟨d, u⟩ := r
    obtain ⟨i, rfl⟩ := hmem a h₁; obtain ⟨i', rfl⟩ := hmem b h₂; obtain ⟨i'', rfl⟩ := hmem d h₃
    simp only [hsh] at hpq hpr
    rcases hg.double (i, s) (i', t) (i'', u) hp hq hr hpq hpr with e | e | e <;>
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)]
  · by_cases h₁ : p.1 = c
    · exact absurd (hone p q h₁ hp hq he) hne
    by_cases h₂ : q.1 = c
    · exact absurd (hone q p h₂ hq hp he.symm).symm hne
    obtain ⟨a, s⟩ := p; obtain ⟨b, t⟩ := q
    obtain ⟨i, rfl⟩ := hmem a h₁; obtain ⟨i', rfl⟩ := hmem b h₂
    simp only [hsh] at he ⊢
    exact hg.transverse (i, s) (i', t) hp hq
      (fun e => hne (by obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e; rfl)) he
  · intro x y e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact hinj' (Prod.ext (hj e₁) e₂)
  · rintro ⟨k, t⟩
    rcases hall k with rfl | ⟨i, rfl⟩
    · exact iff_of_false (fun ⟨x, hx⟩ => hc _ (congrArg Prod.fst hx)) fun h => hdc t h.2
    · rw [hdp, ← hrange (i, t)]
      exact ⟨fun ⟨x, hx⟩ => ⟨x, Prod.ext (hj (congrArg Prod.fst hx)) (congrArg Prod.snd hx :)⟩,
        fun ⟨x, hx⟩ => ⟨x, by simp [hx]⟩⟩
  · intro x
    simp only [hsh, hcurve]
    exact hcross x
  · intro x b
    obtain ⟨x', b', he, h₁, δ, h₀, hle, hk, hno⟩ := hedge x b
    exact ⟨x', b', he, congrArg j h₁, δ, h₀, hle, hk, fun u hu h => hno u hu ((hdp _ u).1 h)⟩
  · show D.numFreeCircles + 1 = Nat.card {k : Fin M.numComponents // ∀ x, j (strand x).1 ≠ k}
    rw [hfree, ← Finite.card_option]
    refine Nat.card_congr (Equiv.ofBijective
      (fun o => o.elim ⟨c, fun x => hc _⟩ fun i => ⟨j i, fun x h => i.2 x (hj h)⟩) ⟨?_, ?_⟩)
    · rintro (_ | a) (_ | b) e <;> have e' := congrArg Subtype.val e <;>
        simp only [Option.elim] at e'
      · rfl
      · exact absurd e'.symm (hc _)
      · exact absurd e' (hc _)
      · exact congrArg some (Subtype.ext (hj e'))
    · rintro ⟨k, hk⟩
      rcases hall k with rfl | ⟨i, rfl⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some ⟨i, fun x h => hk x (congrArg j h)⟩, rfl⟩

/-- The round circle of radius `ε / 2` with the vertical vector of length `ε` is a framed knot. -/
lemma isSpaceKnot_smallCircle {ε : ℝ} (hε : 0 < ε) :
    IsSpaceKnot (fun t => (!₂[ε * cn t / 2, ε * sn t / 2, 0] : E3)) fun _ => ε • vertical where
  smooth := contDiff_euclidean.2 fun i => by
    have := contDiff_sn; have := contDiff_cn
    fin_cases i <;> simp <;> fun_prop
  smooth_framing := contDiff_const
  periodic t := by simp [sn_add_one, cn_add_one]
  injective s t e := exists_eq_add_int
    (by simpa [hε.ne'] using congrArg (· 1) e) (by simpa [hε.ne'] using congrArg (· 0) e)
  independent t := by
    have hd : HasDerivAt (fun t => (!₂[ε * cn t / 2, ε * sn t / 2, 0] : E3))
        !₂[-(ε * π * sn t), ε * π * cn t, 0] t := by
      refine hasDerivAt_iff_hasFDerivAt.2 (hasFDerivWithinAt_univ.1
        (hasFDerivWithinAt_euclidean.2 fun i => hasFDerivWithinAt_univ.2 ?_))
      fin_cases i
      · exact (((hasDerivAt_cn t).const_mul ε).div_const 2).hasFDerivAt.congr_fderiv
          (by ext; simp; ring)
      · exact (((hasDerivAt_sn t).const_mul ε).div_const 2).hasFDerivAt.congr_fderiv
          (by ext; simp; ring)
      · exact (hasDerivAt_const t (0 : ℝ)).hasFDerivAt.congr_fderiv (by ext; simp)
    rw [hd.deriv]
    refine LinearIndependent.pair_iff.2 fun a b e => ?_
    have e0 := congrArg (· 0) e
    have e1 := congrArg (· 1) e
    have e2 := congrArg (· 2) e
    simp [vertical] at e0 e1 e2
    refine ⟨?_, e2.resolve_right hε.ne'⟩
    by_contra ha
    have hεπ : ε * π ≠ 0 := mul_ne_zero hε.ne' Real.pi_ne_zero
    have := sn_sq_add_cn_sq t
    rcases e0 with e0 | e0 <;> rcases e1 with e1 | e1 <;> simp_all

/-- The framed round circle is the model of the trivial knot in the scaled chart. -/
lemma support_smallCircle {ε : ℝ} (hε : 0 < ε) :
    (spaceKnot (isSpaceKnot_smallCircle hε)).support =
      localPiece (ε • · : E3 → E3) unknotModel := by
  have hpt : ∀ q : E3, tangentMap (𝓡 3) (𝓡 3) (ε • · : E3 → E3) ⟨q, vertical⟩ =
      spaceFramedPoint (ε • q) (ε • vertical) := fun q => by
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    have hd : HasFDerivAt (fun x : E3 => ε • x) (ε • ContinuousLinearMap.id ℝ E3) q :=
      (hasFDerivAt_id (𝕜 := ℝ) q).fun_const_smul ε
    show mfderiv (𝓡 3) (𝓡 3) (ε • · : E3 → E3) q vertical = ε • vertical
    rw [mfderiv_eq_fderiv, hd.fderiv]
    rfl
  rw [support_spaceKnot]
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨!₂[cn t / 2, sn t / 2, 0], ⟨⟨?_, by simp⟩, fun i => ?_⟩, ?_⟩
    · simp
      linear_combination (1 / 4 : ℝ) * sn_sq_add_cn_sq t
    · have := Real.abs_cos_le_one (2 * π * t)
      have := Real.abs_sin_le_one (2 * π * t)
      fin_cases i <;> simp [sn, cn, abs_div] <;> linarith
    · refine (hpt _).trans (congrArg (spaceFramedPoint · _) ?_)
      ext i; fin_cases i <;> simp [mul_div_assoc]
  · rintro ⟨q, ⟨⟨h1, h2⟩, -⟩, rfl⟩
    obtain ⟨t, hs, hc⟩ := exists_sn_cn (S := 2 * q 1) (C := 2 * q 0)
      (by linear_combination 4 * h1)
    refine ⟨t, Eq.trans (congrArg (spaceFramedPoint · _) ?_) (hpt q).symm⟩
    ext i; fin_cases i <;> simp [hs, hc, h2] <;> ring

/-- A trivial circle in a ball of the colour `k₀` multiplies the value by `d`. -/
theorem IsDiagrammaticValue.eq_of_trivialCircle (hV : IsDiagrammaticValue k₀ G g t a a' d)
    {φ : E3 → E3} {L L' : FramedLink (𝓡 3) E3}
    (hφ : IsPositiveEmbedding (standardOrientation 3) φ)
    (hL' : AgreesWith φ L.support unknotModel L') (hχ : ∀ q, χ (φ q) = k₀)
    (cL : (toSpatial L).toLink.IsColouredBy χ) (cL' : (toSpatial L').toLink.IsColouredBy χ)
    (hk : (toSpatial L).toLink.KeepsColours (toSpatial L').toLink χ k₀) :
    G L' (fun i => χ (L'.curve i 0)) = d • G L (fun i => χ (L.curve i 0)) := by
  classical
  have hL : AgreesWith φ L.support ∅ L := ⟨hL'.1, by simp [localPiece]⟩
  let S : Bool → Set E3 := fun b => cond b unknotModel ∅
  let F : Bool → FramedLink (𝓡 3) E3 := fun b => cond b L' L
  obtain ⟨ε, hε, Θ, K, Ψ, -, hG⟩ := exists_normalPosition (ι := Bool) (S := S) (L := F)
    (T := ∅) (K := L.support) hφ
    (fun b => by
      cases b
      · exact ⟨fun _ _ => Iff.rfl, fun q hq => hq.elim, fun q hq => hq.elim⟩
      · exact hasTail_unknot)
    (fun b => .inr (by cases b; exacts [fun q hq => hq.elim, fun q hq => hq.2]))
    (fun b => by cases b; exacts [hL, hL'])
  obtain ⟨hψ, -, hN⟩ := hG false
  obtain ⟨hψ', -, hN'⟩ := hG true
  set N := moved (Ψ false) L
  set N' := moved (Ψ true) L'
  replace hN : IsNormalPosition ε K ∅ N := hN
  replace hN' : IsNormalPosition ε K unknotModel N' := hN'
  -- the colours after the isotopies
  let χ' : E3 → κ := fun x => if x ∈ N.image then χ ((Ψ false).invFun 1 x) else k₀
  have hout : ∀ x ∈ N.image, ¬ (|x 0| < 3 * ε ∧ |x 1| < 3 * ε) :=
    fun x hx ⟨h0, h1⟩ => ((hN.mem_image_iff x h0 h1).1 hx).elim
  have hNχ : ∀ i u, χ' (N.curve i u) = χ (L.curve i u) := fun i u => by
    show (if _ then _ else _) = _
    rw [if_pos (show N.curve i u ∈ N.image from N.proj_band_mem_image i u)]
    exact congrArg χ ((Ψ false).left_inv 1 (L.curve i u))
  have hN'χ : ∀ i u, χ' (N'.curve i u) = χ (L'.curve i u) := fun i u => by
    have himg : N.image = (Ψ false).toFun 1 '' L.image := image_moved _ _
    by_cases hq : L'.curve i u ∈ L.image
    · obtain ⟨p, hp, hpx⟩ := hq
      have e : N'.curve i u = (Ψ false).toFun 1 (L'.curve i u) := by
        show (Ψ true).toFun 1 (L'.curve i u) = _
        rw [← hpx, ← proj_push, ← proj_push, hψ' p hp, hψ p hp]
      show (if _ then _ else _) = _
      rw [e, if_pos (himg ▸ mem_image_of_mem _ ⟨p, hp, hpx⟩), (Ψ false).left_inv]
    · obtain h | ⟨y, -, hy⟩ : L'.curve i u ∈ TotalSpace.proj '' L.support ∪ φ '' _ :=
        image_eq_of_agreesWith hL' ▸ L'.proj_band_mem_image i u
      · exact absurd h hq
      rw [← hy, hχ]
      refine if_neg fun h => hq ?_
      obtain ⟨_, ⟨p, hp, rfl⟩, hzx⟩ := himg ▸ h
      have e : (Ψ true).toFun 1 p.proj = (Ψ false).toFun 1 p.proj := by
        rw [← proj_push, ← proj_push, hψ' p hp, hψ p hp]
      exact ⟨p, hp, (Ψ true).injective_toFun 1 (e.trans hzx)⟩
  have cN : (toSpatial N).toLink.IsColouredBy χ' := fun (i : Fin L.numComponents) u =>
    (hNχ i u).trans ((cL i u).trans (hNχ i 0).symm)
  have cN' : (toSpatial N').toLink.IsColouredBy χ' := fun (i : Fin L'.numComponents) u =>
    (hN'χ i u).trans ((cL' i u).trans (hN'χ i 0).symm)
  -- the enlarged link
  set O := spaceKnot (isSpaceKnot_smallCircle hε) with hO
  have hin : ∀ u, |(!₂[ε * cn u / 2, ε * sn u / 2, 0] : E3) 0| < 3 * ε ∧
      |(!₂[ε * cn u / 2, ε * sn u / 2, 0] : E3) 1| < 3 * ε := fun u => by
    have := abs_le.1 (Real.abs_cos_le_one (2 * π * u))
    have := abs_le.1 (Real.abs_sin_le_one (2 * π * u))
    simp only [sn, cn, abs_lt]
    constructor <;> constructor <;> simp <;> nlinarith
  have hd : Disjoint N.image O.image := by
    rw [hO, image_spaceKnot, disjoint_right]
    rintro _ ⟨u, rfl⟩ hx
    exact hout _ hx (hin u)
  set M := N.union O hd
  have hsupp : M.support = N'.support := by
    rw [FramedLink.support_union, support_smallCircle hε, hN'.agreesWith.2, hN.agreesWith.2]
    simp [localPiece]
  let j : Fin N.numComponents → Fin M.numComponents := Fin.castAdd O.numComponents
  let o : Fin M.numComponents := Fin.natAdd N.numComponents (0 : Fin 1)
  have hall : ∀ k, k = o ∨ k ∈ range j := fun k => by
    induction k using Fin.addCases with
    | left i => exact .inr ⟨i, rfl⟩
    | right i =>
      exact .inl (congrArg (Fin.natAdd N.numComponents) (Subsingleton.elim (α := Fin 1) i 0))
  have hjo : ∀ i, j i ≠ o := fun i e => by
    have hlt : (i : ℕ) < N.numComponents := i.isLt
    have he : (i : ℕ) = N.numComponents + 0 := congrArg Fin.val e
    omega
  have hband : ∀ i, M.band (j i) = N.band i := fun i => Fin.append_left _ _ i
  have hbando : M.band o = O.band (0 : Fin 1) := Fin.append_right _ _ _
  have hcurve : ∀ i, (toSpatial M).toLink.curve (j i) = (toSpatial N).toLink.curve i :=
    fun i => funext fun u => congrArg TotalSpace.proj (congrFun (hband i) u)
  have hcurveo : (toSpatial M).toLink.curve o = fun u => !₂[ε * cn u / 2, ε * sn u / 2, 0] :=
    funext fun u => congrArg TotalSpace.proj (congrFun hbando u)
  have hsho : (toSpatial M).toLink.shadow o = fun u => (ε * cn u / 2, ε * sn u / 2) := by
    funext u
    simp [Link.shadow, hcurveo]
  have hMo : ∀ u, χ' ((toSpatial M).toLink.curve o u) = k₀ := fun u => by
    rw [hcurveo]
    exact if_neg fun h => hout _ h (hin u)
  have hMj : ∀ i u, χ' ((toSpatial M).toLink.curve (j i) u) = χ' (N.curve i u) := fun i u =>
    congrArg χ' (congrFun (hcurve i) u)
  have cM : (toSpatial M).toLink.IsColouredBy χ' := fun k u => by
    rcases hall k with rfl | ⟨i, rfl⟩
    · rw [hMo, hMo]
    · rw [hMj, hMj]
      exact cN i u
  have hMN : M.IsColouredStep k₀ (fun k => χ' ((toSpatial M).toLink.curve k 0)) N'
      (fun k => χ' (N'.curve k 0)) := by
    refine FramedLink.isColouredStep_of_support_eq hsupp
      (fun k l s u e => ((cM k s).symm.trans (congrArg χ' e)).trans (cN' l u)) fun k hkne => ?_
    obtain rfl | ⟨i, rfl⟩ := hall k
    · exact absurd (hMo 0) hkne
    rw [hMj, hNχ] at hkne
    obtain ⟨l, q, hq⟩ := hk i hkne
    refine ⟨l, q.toFun, q.smooth.continuous, by simpa using q.map_add_one 0, fun u => ?_⟩
    show (Ψ true).toFun 1 (L'.curve l (q.toFun u)) = (M.band (j i) u).proj
    rw [hband, show L'.curve l (q.toFun u) = L.curve i u from hq u]
    show (Ψ true).toFun 1 (L.band i u).proj = (Ψ false).toFun 1 (L.band i u).proj
    have hp : L.band i u ∈ L.support := mem_iUnion.2 ⟨i, u, rfl⟩
    rw [← proj_push, ← proj_push, hψ' _ hp, hψ _ hp]
  -- the codes
  obtain ⟨D, hD⟩ := hN.isGeneric.exists_isProjectionOf
  obtain ⟨hgN, v, hv⟩ := hD
  obtain ⟨hgM, hvM⟩ := isProjectionVia_addCircle (M := (toSpatial M).toLink) hgN hv j
    (Fin.castAdd_injective _ _) o hjo hall
    hcurve (fun u e => by
      rw [hsho, ((((hasDerivAt_cn u).const_mul ε).div_const 2).prodMk
        (((hasDerivAt_sn u).const_mul ε).div_const 2)).deriv, Prod.mk_eq_zero] at e
      have := sn_sq_add_cn_sq u
      have hπ := Real.pi_ne_zero
      obtain ⟨e0, e1⟩ := e
      simp [hε.ne', hπ] at e0 e1
      simp [e0, e1] at this)
    (fun s u e => by
      simp only [hsho, Prod.mk.injEq] at e
      exact exists_eq_add_int (mul_left_cancel₀ hε.ne' (by linarith [e.2]))
        (mul_left_cancel₀ hε.ne' (by linarith [e.1])))
    (fun i s u e => by
      refine hout _ (FramedLink.mem_image.2 ⟨i, s, rfl⟩) ?_
      rw [hsho, Link.shadow, Prod.mk.injEq] at e
      have := hin u
      simp at this ⊢
      show |N.curve i s 0| < _ ∧ |N.curve i s 1| < _
      rw [show N.curve i s 0 = ε * cn u / 2 from e.1,
        show N.curve i s 1 = ε * sn u / 2 from e.2]
      exact this)
  obtain ⟨inst, hDN, hcol, hcirc⟩ := LinkDiagram.IsProjectionOf.exists_colouring_of_crossingList
    ⟨hgN, v, hv⟩ (fun i => χ' ((toSpatial N).toLink.curve i 0)) (hv.isCrossingList hgN)
    hv.followsOrder hv.2.2.2.2 fun c => (hv.2.2.1 c).2.2
  obtain ⟨inst', hDM, hcolM, hcircM⟩ := LinkDiagram.IsProjectionOf.exists_colouring_of_crossingList
    ⟨hgM, _, hvM⟩ (fun k => χ' ((toSpatial M).toLink.curve k 0)) (hvM.isCrossingList hgM)
    hvM.followsOrder hvM.2.2.2.2 fun c => (hvM.2.2.1 c).2.2
  have hcircles : D.addCircle.circleColours = k₀ ::ₘ D.circleColours := by
    rw [hcircM, hcirc]
    refine (map_unvisited_of_cons v j (Fin.castAdd_injective _ _) o hjo hall _).trans ?_
    exact congrArg₂ (· ::ₘ ·) (hMo 0) (congrArg (Multiset.map · _) (funext fun i => hMj i 0))
  have hval := hV.circle (inst := inst) (inst' := inst')
    (LinkDiagram.IsProjectionOf.isPlanar ⟨hgN, v, hv⟩)
    (fun x => (hcolM x).trans ((hMj _ 0).trans (hcol x).symm)) hcircles
  -- one change of the framing of colour `k₀`
  have hgN' := hN.isGeneric.immersed
  have hgM' := hgM.immersed
  have hshift : colourShift k₀ M.isFramedLinkBand
      (isFramedLinkBand_vertical (L := (toSpatial M).toLink) hgM' hε.ne')
      (fun k => χ' ((toSpatial M).toLink.curve k 0)) =
      colourShift k₀ N.isFramedLinkBand
        (isFramedLinkBand_vertical (L := (toSpatial N).toLink) hgN' hε.ne')
        (fun i => χ' ((toSpatial N).toLink.curve i 0)) := by
    simp only [colourShift, Finset.sum_filter]
    refine (Fin.sum_univ_add (a := N.numComponents) (b := 1) _).trans ?_
    rw [Fin.sum_univ_one]
    have hvo : M.band o = (verticalVersion hgM' hε.ne').band o := funext fun u => by
      show M.band o u = ⟨(toSpatial M).toLink.curve o u, ε • vertical⟩
      rw [hcurveo, hbando]; rfl
    have hz : (toSpatial M).linkingMatrix o o =
        (toSpatial (verticalVersion hgM' hε.ne')).linkingMatrix o o :=
      linkingMatrix_congr hvo hvo Iff.rfl
    refine (add_eq_left.2 ?_).trans (Finset.sum_congr rfl fun i _ => ?_)
    · exact ite_eq_right_iff.2 fun _ => sub_eq_zero.2 hz
    refine if_congr (Eq.congr_left (hMj i 0)) (congrArg₂ (· - ·)
      (linkingMatrix_congr (hband i) (hband i) (iff_of_true rfl rfl)) ?_) rfl
    have hv' : (verticalVersion hgM' hε.ne').band (j i) = (verticalVersion hgN' hε.ne').band i :=
      funext fun u => TotalSpace.ext (congrFun (hcurve i) u) HEq.rfl
    exact linkingMatrix_congr hv' hv' (iff_of_true rfl rfl)
  have eL' : G L' (fun i => χ (L'.curve i 0)) =
      G M (fun k => χ' ((toSpatial M).toLink.curve k 0)) :=
    ((hV.step (isColouredStep_moved k₀ (Ψ true) L' _)).trans
      (congrArg (G N') (funext fun i => (hN'χ i 0).symm))).trans (hV.step hMN).symm
  have eL : G L (fun i => χ (L.curve i 0)) = G N (fun i => χ' ((toSpatial N).toLink.curve i 0)) :=
    (hV.step (isColouredStep_moved k₀ (Ψ false) L _)).trans
      (congrArg (G N) (funext fun i => (hNχ i 0).symm))
  rw [eL', eL,
    show G M (fun k => χ' ((toSpatial M).toLink.curve k 0)) = _ from hV.frame M.isFramedLinkBand
      (isFramedLinkBand_vertical (L := (toSpatial M).toLink) hgM' hε.ne') (fun _ _ => rfl) _,
    show G N (fun i => χ' ((toSpatial N).toLink.curve i 0)) = _ from hV.frame N.isFramedLinkBand
      (isFramedLinkBand_vertical (L := (toSpatial N).toLink) hgN' hε.ne') (fun _ _ => rfl) _,
    hshift, smul_comm d]
  exact congrArg _ (((hV.code hgM' hε.ne' hDM).trans hval).trans
    (congrArg (d • ·) (hV.code hgN' hε.ne' hDN).symm))

end Canon.Skein.SpaceBracket
