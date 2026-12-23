/-
The linking matrix of the circles of the dots.
-/
import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.Knot.FlatLink
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.FramedLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.HandleSlideLinking
import Canon.Trisection.Proofs.Evaluation.PlumbingCoords

/-!
# The linking matrix of the dots

A link whose shadow is embedded has linking matrix zero with the blackboard framing.  So the
framed links that an isotopy carries to the circles of the dots of a plumbed link have linking
matrix zero: they are split unknots with the framing zero.

## Main results

* `HandleCalculus.linkingMatrix_blackboard_eq_zero`: a link without double points.
* `HandleCalculus.IsPlumbed.linkingMatrix_eq_zero`: the links isotopic to the circles.
-/

noncomputable section

open Set

namespace HandleCalculus

open Canon (SpatialFramedLink)

/-- A link in general position without double points has linking matrix zero with the blackboard
framing. -/
theorem linkingMatrix_blackboard_eq_zero {L : Canon.Link} (hg : L.IsGeneric)
    (hn : ∀ p, ¬ L.IsDoublePoint p) : (L.blackboard hg.immersed).linkingMatrix = 0 := by
  let V := (Canon.LinkDiagram.crossinglessDrawing hg hn).toVisits
  ext i j
  rw [Matrix.zero_apply]
  have : IsEmpty (Fin (Canon.LinkDiagram.circles L.numComponents).numCrossings) := Fin.isEmpty'
  by_cases h : i = j
  · subst h
    refine (dif_pos rfl).trans ((V.framingNumber_blackboard i).trans ?_)
    simp
  · refine (dif_neg h).trans ((V.linkingNumber_eq_sum_sign h).trans ?_)
    simp

variable {n q : ℕ} {P : PlumbingCharts n} {M : Canon.Link}

/-- **The circles of the dots have linking matrix zero**, and so does every framed link that an
isotopy of a join carries to them. -/
theorem IsPlumbed.linkingMatrix_eq_zero (h : IsPlumbed P M) (d : Fin q → Fin n)
    (hd : Function.Injective d) {F K : SpatialFramedLink} (hKF : K.IsApart F)
    (eK : Fin K.numComponents ≃ Fin M.numComponents) (eF : Fin F.numComponents ≃ Fin q)
    (hiso : (K.join F hKF).IsIsotopicVia (h.dottedFramedLink d hd)
      (finSumFinEquiv.symm.trans ((eK.sumCongr eF).trans finSumFinEquiv))) :
    F.linkingMatrix = 0 := by
  let D : Canon.Link :=
    { numComponents := q
      curve := fun i => (h.dottedLink d hd).curve (Fin.natAdd M.numComponents i)
      smooth := fun i => (h.dottedLink d hd).smooth _
      periodic := fun i => (h.dottedLink d hd).periodic _
      deriv_ne_zero := fun i => (h.dottedLink d hd).deriv_ne_zero _
      eq_imp := fun i j s t e =>
        ((h.dottedLink d hd).eq_imp _ _ s t e).imp_left (Fin.natAdd_injective _ _ ·) }
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := left_mem_Ico.2 one_pos
  have hsh : ∀ i t, D.shadow i t = shadowPoint (P.dot 0 (d i) t) := fun i t =>
    congrArg (fun c : ℝ → EuclideanSpace ℝ (Fin 3) => shadowPoint (c t))
      (h.dottedLink_curve_natAdd d hd i)
  have himm : ∀ i t, deriv (D.shadow i) t ≠ 0 := fun i =>
    h.immersed_dottedLink d hd (Fin.natAdd M.numComponents i)
  have hinj : ∀ i j s t, D.shadow i s = D.shadow j t → i = j ∧ ∃ k : ℤ, t = s + k :=
    fun i j s t e => (P.shadow_dot_eq_imp h0 (by rw [← hsh, ← hsh, e])).imp_left (hd ·)
  have hn : ∀ p, ¬ D.IsDoublePoint p := by
    rintro ⟨i, t⟩ ⟨q', -, hne, e⟩
    exact hne (hinj _ _ _ _ e)
  have hsame : ∀ x y : Fin q × ℝ, x.2 ∈ Ico (0 : ℝ) 1 → y.2 ∈ Ico (0 : ℝ) 1 →
      D.shadow x.1 x.2 = D.shadow y.1 y.2 → x = y := fun x y hx hy e => by
    obtain ⟨hij, k, hk⟩ := hinj _ _ _ _ e
    have h1 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hy.1, hx.2]
    have h2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hy.2, hx.1]
    rw [Int.cast_lt] at h1 h2
    obtain rfl : k = 0 := by omega
    exact Prod.ext hij (by simpa using hk.symm)
  have hg : D.IsGeneric := ⟨himm, fun x y _ hx hy _ e _ => .inl (hsame x y hx hy e),
    fun x y hx hy hne e => absurd (hsame x y hx hy e) hne⟩
  ext a b
  have h1 : (K.join F hKF).linkingMatrix (Fin.natAdd K.numComponents a)
      (Fin.natAdd K.numComponents b) = F.linkingMatrix a b :=
    SpatialFramedLink.linkingMatrix_eq_of_curves (Fin.natAdd_injective _ _).eq_iff.symm
      (SpatialFramedLink.join_curve_right hKF a) (SpatialFramedLink.join_curve_right hKF b)
      (SpatialFramedLink.join_framing_right hKF a)
  have hσ : ∀ c, (finSumFinEquiv.symm.trans ((eK.sumCongr eF).trans finSumFinEquiv))
      (Fin.natAdd K.numComponents c) = Fin.natAdd M.numComponents (eF c) := fun c => by
    show finSumFinEquiv ((eK.sumCongr eF) (finSumFinEquiv.symm (Fin.natAdd K.numComponents c))) = _
    rw [finSumFinEquiv_symm_apply_natAdd]
    rfl
  have h2 : (h.dottedFramedLink d hd).linkingMatrix (Fin.natAdd M.numComponents (eF a))
      (Fin.natAdd M.numComponents (eF b)) = (K.join F hKF).linkingMatrix
        (Fin.natAdd K.numComponents a) (Fin.natAdd K.numComponents b) :=
    (congrArg₂ (h.dottedFramedLink d hd).linkingMatrix (hσ a).symm (hσ b).symm).trans
      (hiso.linkingMatrix_eq _ _)
  have h3 : (h.dottedFramedLink d hd).linkingMatrix (Fin.natAdd M.numComponents (eF a))
      (Fin.natAdd M.numComponents (eF b)) = (D.blackboard himm).linkingMatrix (eF a) (eF b) :=
    SpatialFramedLink.linkingMatrix_eq_of_curves (Fin.natAdd_injective _ _).eq_iff.symm rfl rfl rfl
  rw [Matrix.zero_apply, ← h1, ← h2, h3]
  exact congrFun (congrFun (linkingMatrix_blackboard_eq_zero hg hn) (eF a)) (eF b)

end HandleCalculus

end
