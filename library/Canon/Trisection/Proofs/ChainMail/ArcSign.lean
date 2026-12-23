/-
Coordinates at the triangles and their sense at the arcs of the blocks.
-/
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.LevelStrands
import Canon.Trisection.Proofs.ChainMail.Flow
import Canon.Trisection.Proofs.ChainMail.Sign
import Canon.Trisection.Proofs.ChainMail.TriangleChart

/-!
# Coordinates at the triangles and their sense at the arcs

Each triangle has linear coordinates with the two planes in the negative sense.  In such
coordinates the two further vertices of a 4-simplex at an arc, that missed by the face where the
arc leaves first, are positively ordered in the first plane.

## Main results

* `HandleCalculus.ChainMail.exists_triangleChart`: the coordinates;
* `HandleCalculus.ChainMail.IsVelocity.isPositiveFrame_iff_det`: frames in a 4-simplex by their
  velocities;
* `HandleCalculus.ChainMail.IsTriangleChart.arc_det_pos`: the order at an arc.
-/

open Set Filter Function Topology Module AbstractSimplicialComplex Matrix
open scoped Manifold ContDiff
open Canon (IsPositiveFrame)
open CraneYetter.Bridge (combinatorialFourManifold)
open Canon.CraneYetter (arcTriangle fingerFace arcEnd arcSimplex isPositive triangleVector)

noncomputable section

namespace HandleCalculus.ChainMail

/-- The model of four-space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The axes of the two planes. -/
def planeAxes : Fin 4 → ℂ × ℂ := ![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)]

/-- Where the columns sum to zero the minors omitting a row agree up to the sign of the
permutation. -/
theorem det_minor_perm (E : Fin 5 → Fin 4 → ℝ) (hE : ∀ i, ∑ k, E k i = 0)
    (σ : Equiv.Perm (Fin 5)) :
    (Matrix.of fun k i => E (σ k.succ) i).det =
      (Equiv.Perm.sign σ : ℝ) * (Matrix.of fun k i : Fin 4 => E k.succ i).det := by
  have key : ∀ E : Fin 5 → Fin 4 → ℝ, (∀ i, ∑ k, E k i = 0) →
      (Matrix.of fun k => Fin.cons (1 : ℝ) (E k)).det =
        5 * (Matrix.of fun k i : Fin 4 => E k.succ i).det := by
    intro E hE
    have h := Matrix.det_updateRow_sum (Matrix.of fun k => Fin.cons (1 : ℝ) (E k)) 0 fun _ => 1
    rw [one_smul] at h
    rw [← h, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hz : ∀ i : Fin 4, (∑ k, (1 : ℝ) • (Matrix.of fun k => Fin.cons (1 : ℝ) (E k)) k)
        i.succ = 0 := fun i => by
      refine (Finset.sum_apply _ _ _).trans ?_
      simpa using hE i
    have h5 : (∑ k, (1 : ℝ) • (Matrix.of fun k => Fin.cons (1 : ℝ) (E k)) k) 0 = 5 := by
      refine (Finset.sum_apply _ _ _).trans ?_
      simp
    simp only [Matrix.updateRow_self, hz, h5, Fin.val_zero, pow_zero, one_mul, mul_zero,
      zero_mul, Finset.sum_const_zero, add_zero]
    congr 1
  have h := Matrix.det_permute σ (Matrix.of fun k => Fin.cons (1 : ℝ) (E k))
  have hp := key (fun k => E (σ k)) fun i => (Equiv.sum_comp σ fun k => E k i).trans (hE i)
  rw [key E hE] at h
  have := hp.symm.trans h
  linarith

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {T : TriangulationB M} {W : Finset (Fin T.numVertices) → M → E4 →L[ℝ] (Fin T.numVertices → ℝ)}

/-- **Frames in a 4-simplex.** A frame at a point of a 4-simplex is positive exactly where the
determinant of its velocities at the last four vertices has the sign of the simplex. -/
theorem IsVelocity.isPositiveFrame_iff_det (hT : T.IsOfClass (𝓡 4) 1) (hW : IsVelocity T W)
    {o : Manifold.Orientation (𝓡 4) M} {oT : T.Orientation 4}
    (hoT : Manifold.IsFundamentalCycle o oT.singularChain)
    (hK : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex)
    (ξ : (combinatorialFourManifold T hK oT).Simplex 4) {y : M}
    (hy : coord T y ∈ closedFace ξ.vertices) (U : Fin 4 → E4) :
    (IsPositiveFrame (o.toFun y) (fun i => U (Fin.cast finrank_euclideanSpace_fin i)) ↔
      0 < (((combinatorialFourManifold T hK oT).sign ξ : ℤ) : ℝ) *
        (Matrix.of fun k i : Fin 4 => W ξ.vertices y (U i) (ξ.1 k.succ)).det) ∧
    (IsPositiveFrame (-o.toFun y) (fun i => U (Fin.cast finrank_euclideanSpace_fin i)) ↔
      (((combinatorialFourManifold T hK oT).sign ξ : ℤ) : ℝ) *
        (Matrix.of fun k i : Fin 4 => W ξ.vertices y (U i) (ξ.1 k.succ)).det < 0) := by
  classical
  have htop : IsTop T ξ.vertices := ⟨ξ.2.2, ξ.card_vertices⟩
  obtain ⟨hinj, himg, hsur⟩ := hW.bijective y _ htop hy
  have hmem : ∀ k, ξ.1 k ∈ ξ.vertices := fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have hξ : Injective ξ.1 := ξ.injective
  choose V hV using fun i : Fin 4 => hsur (Pi.single (ξ.1 i.succ) 1 - Pi.single (ξ.1 0) 1)
    (fun v hv => by
      have h1 : v ≠ ξ.1 i.succ := fun e => hv (e ▸ hmem _)
      have h0 : v ≠ ξ.1 0 := fun e => hv (e ▸ hmem _)
      simp [h1, h0]) (by simp)
  have hcoef : ∀ (g : Fin 4 → ℝ) (k : Fin 4),
      W ξ.vertices y (∑ i, g i • V i) (ξ.1 k.succ) = g k := fun g k => by
    simp [map_sum, hV, Pi.single_apply, hξ.eq_iff, Fin.succ_ne_zero]
  have hli : LinearIndependent ℝ V := Fintype.linearIndependent_iff.2 fun g hg k => by
    have := hcoef g k
    rw [hg] at this
    simpa using this.symm
  let b₀ := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  let b := b₀.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ))).symm
  have hbV : ⇑b = fun i => V (Fin.cast finrank_euclideanSpace_fin i) := by
    funext i
    simp [b, b₀]
  have hrep : ∀ u k, b₀.repr u k = W ξ.vertices y u (ξ.1 k.succ) := fun u k => by
    conv_rhs => rw [← b₀.sum_repr u]
    simpa [b₀] using (hcoef (fun i => b₀.repr u i) k).symm
  have hdet : b.det (fun i => U (Fin.cast finrank_euclideanSpace_fin i)) =
      (Matrix.of fun k i : Fin 4 => W ξ.vertices y (U i) (ξ.1 k.succ)).det := by
    rw [Basis.det_reindex, Basis.det_apply]
    refine congrArg Matrix.det (Matrix.ext fun k i => ?_)
    simp [Basis.toMatrix_apply, hrep]
  have hsgn : IsPositiveFrame (o.toFun y) b ↔ (combinatorialFourManifold T hK oT).sign ξ = 1 := by
    rw [hbV]
    exact isPositiveFrame_iff_combinatorialSign hT hW hoT hK ξ hy hV
  rw [← hdet]
  set v := fun i => U (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ)) i)
  have k₁ : IsPositiveFrame (E := E4) b.orientation v ↔ 0 < b.det v :=
    Canon.Basis.isPositiveFrame_orientation b
  have k₂ : IsPositiveFrame (E := E4) (-b.orientation) v ↔ b.det v < 0 :=
    Canon.isPositiveFrame_neg_rayOfNeZero _
  rcases Basis.orientation_eq_or_eq_neg b (o.toFun y) with ho | ho
  · have h1 : (combinatorialFourManifold T hK oT).sign ξ = 1 :=
      hsgn.1 (ho ▸ Canon.isPositiveFrame_orientation_self b)
    simp only [h1, Units.val_one, Int.cast_one, one_mul]
    rw [ho]
    exact ⟨k₁, k₂⟩
  · have h1 : (combinatorialFourManifold T hK oT).sign ξ = -1 := by
      rcases Int.units_eq_one_or ((combinatorialFourManifold T hK oT).sign ξ) with h | h
      · exact absurd (hsgn.2 h) (by
          rw [ho]
          exact (Canon.isPositiveFrame_orientation_self b).not_neg)
      · exact h
    simp only [h1, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      neg_pos, neg_lt_zero]
    refine ⟨(congrArg (IsPositiveFrame (E := E4) · v) ho).to_iff.trans k₂,
      (congrArg (IsPositiveFrame (E := E4) · v)
        ((congrArg Neg.neg ho).trans (neg_neg b.orientation))).to_iff.trans k₁⟩

/-- **Coordinates at a triangle.** At the barycentre of a triangle there are linear coordinates
with the two planes in the negative sense. -/
theorem exists_triangleChart (hT : T.IsOfClass (𝓡 4) 1) (hW : IsVelocity T W)
    (o : Manifold.Orientation (𝓡 4) M) {p : Fin 3 → Fin T.numVertices} (hp : Injective p) {q : M}
    (h3 : ∀ i, coord T q (p i) = 1 / 3) (h0 : ∀ v, v ∉ range p → coord T q v = 0) :
    ∃ ψ, IsTriangleChart T W p q ψ ∧
      IsPositiveFrame (-o.toFun q)
        (fun i => ψ (planeAxes (Fin.cast finrank_euclideanSpace_fin i))) := by
  classical
  obtain ⟨j₀, hj₀, hq₀⟩ := exists_isTop_coord hT q
  set d : ℂ → Fin T.numVertices → ℝ := fun w v =>
    if v = p 0 then 2 / 3 * w.re else if v = p 1 then -(1 / 3) * w.re + w.im / √3
    else if v = p 2 then -(1 / 3) * w.re - w.im / √3 else 0
  have hd0 : ∀ w v, v ∉ range p → d w v = 0 := fun w v hv => by
    have h : ∀ i, v ≠ p i := fun i e => hv ⟨i, e.symm⟩
    simp [d, h]
  have hdp : ∀ w, d w (p 0) = 2 / 3 * w.re ∧ d w (p 1) = -(1 / 3) * w.re + w.im / √3 ∧
      d w (p 2) = -(1 / 3) * w.re - w.im / √3 := fun w => by simp [d, hp.eq_iff]
  have hds : ∀ w, ∑ v, d w v = 0 := fun w => by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image p)) fun v _ hv =>
      hd0 w v fun ⟨i, hi⟩ => hv (hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)),
      Finset.sum_image fun _ _ _ _ h => hp h, Fin.sum_univ_three, (hdp w).1, (hdp w).2.1,
      (hdp w).2.2]
    ring
  have hdv : ∀ w, triangleVector p (d w) = w := fun w => by
    simp only [triangleVector, (hdp w).1, (hdp w).2.1, (hdp w).2.2]
    apply Complex.ext
    · simp only; ring
    · simp only
      field_simp
      ring
  have hdz : ∀ w v, coord T q v = 0 → d w v = 0 := fun w v hv => hd0 w v fun ⟨i, hi⟩ => by
    rw [← hi, h3] at hv
    norm_num at hv
  choose V hV using fun w => hW.carrier q (d w) (hdz w) (hds w)
  have hinj := (hW.bijective q j₀ hj₀ hq₀).1
  let L : ℂ →ₗ[ℝ] E4 :=
    { toFun := fun w => V w
      map_add' := fun w w' => hinj (by
        rw [map_add, hV _ _ hj₀ hq₀, hV _ _ hj₀ hq₀, hV _ _ hj₀ hq₀]
        funext v
        simp only [d, Pi.add_apply, Complex.add_re, Complex.add_im]
        split_ifs <;> ring)
      map_smul' := fun r w => hinj (by
        rw [map_smul, hV _ _ hj₀ hq₀, hV _ _ hj₀ hq₀]
        funext v
        simp only [d, Pi.smul_apply, smul_eq_mul, Complex.smul_re, Complex.smul_im,
          RingHom.id_apply]
        split_ifs <;> ring) }
  have hL : Injective L := fun w w' e => by
    rw [← hdv w, ← hdv w', ← hV w j₀ hj₀ hq₀, ← hV w' j₀ hj₀ hq₀]
    exact congrArg (fun u => triangleVector p (W j₀ q u)) e
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range L)
  have hrank : finrank ℝ C = finrank ℝ ℂ := by
    have := Submodule.finrank_add_eq_of_isCompl hC
    rw [LinearMap.finrank_range_of_inj hL, finrank_euclideanSpace_fin,
      Complex.finrank_real_complex] at this
    rw [Complex.finrank_real_complex]
    omega
  let e : ℂ ≃ₗ[ℝ] C := LinearEquiv.ofFinrankEq _ _ hrank.symm
  let ψ : (ℂ × ℂ) ≃L[ℝ] E4 := ((e.prodCongr (LinearEquiv.ofInjective L hL)).trans
    (Submodule.prodEquivOfIsCompl _ _ hC.symm)).toContinuousLinearEquiv
  have hψ : ∀ z w, ψ (z, w) = (e z : E4) + L w := fun z w => by
    simp [ψ, Submodule.coe_prodEquivOfIsCompl']
  have hchart : ∀ ψ' : (ℂ × ℂ) ≃L[ℝ] E4, (∀ w, ψ' (0, w) = L w) → IsTriangleChart T W p q ψ' :=
    fun ψ' h => ⟨hp, h3, h0, fun w j hj hy => by
      rw [h, show W j q (L w) = d w from hV w j hj hy]
      exact ⟨hd0 w, hdv w⟩⟩
  set v : Fin (finrank ℝ E4) → E4 :=
    fun i => ψ (planeAxes (Fin.cast finrank_euclideanSpace_fin i)) with hv'
  by_cases hpos : IsPositiveFrame (-o.toFun q) v
  · exact ⟨ψ, hchart ψ fun w => by simp [hψ], hpos⟩
  let ψ' : (ℂ × ℂ) ≃L[ℝ] E4 :=
    (Complex.conjCLE.prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)).trans ψ
  refine ⟨ψ', hchart ψ' fun w => by simp [ψ', hψ], ?_⟩
  set i₀ : Fin (finrank ℝ E4) := (finCongr finrank_euclideanSpace_fin).symm 1
  let B : Basis (Fin (finrank ℝ E4)) ℝ E4 :=
    (((Complex.basisOneI.prod Complex.basisOneI).reindex finSumFinEquiv).map
      ψ.toLinearEquiv).reindex (finCongr finrank_euclideanSpace_fin).symm
  have hB : ⇑B = v := by
    funext i
    obtain ⟨k, rfl⟩ := (finCongr finrank_euclideanSpace_fin).symm.surjective i
    fin_cases k <;> simp [B, v, planeAxes, finSumFinEquiv, Fin.addCases]
  have e' : (fun i => ψ' (planeAxes (Fin.cast finrank_euclideanSpace_fin i))) =
      Function.update v i₀ (-v i₀) := by
    funext i
    obtain ⟨k, rfl⟩ := (finCongr finrank_euclideanSpace_fin).symm.surjective i
    rw [Function.update_apply]
    fin_cases k <;> simp [i₀, v, ψ', planeAxes, ← map_neg]
  have hflip : ∀ r : Orientation ℝ E4 (Fin (finrank ℝ E4)),
      ¬IsPositiveFrame (-r) v → IsPositiveFrame (-r) (Function.update v i₀ (-v i₀)) := by
    intro r hpos
    induction r using Module.Ray.ind with | h f hf =>
    rw [Canon.isPositiveFrame_neg_rayOfNeZero] at hpos ⊢
    rw [AlternatingMap.map_update_neg, Function.update_eq_self]
    have hne : f B ≠ 0 := (AlternatingMap.map_basis_ne_zero_iff B f).2 hf
    rw [hB] at hne
    exact neg_lt_zero.2 (lt_of_le_of_ne (not_lt.1 hpos) (Ne.symm hne))
  rw [e']
  exact hflip _ hpos

/-- **The order at an arc.** In negative coordinates at the triangle of an arc the vertex missed
by the face where the arc leaves and that missed by the face where it enters are positively
ordered in the first plane. -/
theorem IsTriangleChart.arc_det_pos (hT : T.IsOfClass (𝓡 4) 1) (hW : IsVelocity T W)
    {o : Manifold.Orientation (𝓡 4) M} {oT : T.Orientation 4}
    (hoT : Manifold.IsFundamentalCycle o oT.singularChain)
    (hK : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex)
    {p : Fin 3 → Fin T.numVertices} {q : M} {ψ : (ℂ × ℂ) ≃L[ℝ] E4}
    (h : IsTriangleChart T W p q ψ)
    (hneg : IsPositiveFrame (-o.toFun q)
      (fun i => ψ (planeAxes (Fin.cast finrank_euclideanSpace_fin i))))
    (ξ : (combinatorialFourManifold T hK oT).Simplex 4) (a : Fin 10)
    (hp : p = fun i => ξ.1 (arcTriangle a i)) :
    coord T q ∈ closedFace ξ.vertices ∧
      let va := ξ.1 (fingerFace (isPositive _ ξ) (arcEnd (isPositive _ ξ) a true).1)
      let vb := ξ.1 (fingerFace (isPositive _ ξ) (arcEnd (isPositive _ ξ) a false).1)
      va ∉ range p ∧ vb ∉ range p ∧
      0 < W ξ.vertices q (ψ (1, 0)) va * W ξ.vertices q (ψ (Complex.I, 0)) vb -
        W ξ.vertices q (ψ (Complex.I, 0)) va * W ξ.vertices q (ψ (1, 0)) vb := by
  classical
  obtain ⟨σ, hσ, hsign⟩ :=
    exists_perm_eq_arcFrame (isPositive (combinatorialFourManifold T hK oT) ξ) a
  have hmem : ∀ k, ξ.1 k ∈ ξ.vertices := fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have hy : coord T q ∈ closedFace ξ.vertices := ⟨coord_mem_stdSimplex T q, fun v hv =>
    h.coord_eq_zero v (by
      rintro ⟨i, rfl⟩
      exact hv (hp ▸ hmem _))⟩
  have htop : IsTop T ξ.vertices := ⟨ξ.2.2, ξ.card_vertices⟩
  have hs0 : σ 0 = arcTriangle a 0 := by rw [hσ]; rfl
  have hs1 : σ 1 = arcTriangle a 1 := by rw [hσ]; rfl
  have hs2 : σ 2 = arcTriangle a 2 := by rw [hσ]; rfl
  have hs3 : σ 3 = fingerFace (isPositive (combinatorialFourManifold T hK oT) ξ)
      (arcEnd (isPositive (combinatorialFourManifold T hK oT) ξ) a false).1 := by
    rw [hσ]; rfl
  have hs4 : σ 4 = fingerFace (isPositive (combinatorialFourManifold T hK oT) ξ)
      (arcEnd (isPositive (combinatorialFourManifold T hK oT) ξ) a true).1 := by
    rw [hσ]; rfl
  have hξ : Injective ξ.1 := ξ.injective
  have hpσ : ∀ i : Fin 3, p i = ξ.1 (σ (Fin.castLE (by norm_num) i)) := fun i => by
    rw [hp]
    fin_cases i <;> simp [hs0, hs1, hs2]
  have hout : ∀ k : Fin 5, 3 ≤ (k : ℕ) → ξ.1 (σ k) ∉ range p := by
    rintro k hk ⟨i, hi⟩
    rw [hpσ] at hi
    have := congrArg Fin.val (σ.injective (hξ hi))
    simp at this
    omega
  refine ⟨hy, ?_⟩
  rw [← hs3, ← hs4]
  refine ⟨hout 4 (by simp), hout 3 (by simp), ?_⟩
  set U : Fin 4 → E4 := fun i => ψ (planeAxes i)
  have hdet := (hW.isPositiveFrame_iff_det hT hoT hK ξ hy U).2.1 hneg
  set E : Fin 5 → Fin 4 → ℝ := fun k i => W ξ.vertices q (U i) (ξ.1 k)
  have hsum : ∀ i, ∑ k, E k i = 0 := fun i => by
    obtain ⟨h1, h2⟩ := (hW.bijective q _ htop hy).2.1 (U i)
    refine Eq.trans ?_ h2
    rw [← Finset.sum_subset (Finset.subset_univ ξ.vertices) fun v _ hv => h1 v hv]
    exact (Finset.sum_image fun _ _ _ _ e => hξ e).symm
  have hperm := det_minor_perm E hsum σ
  have hss : ((Equiv.Perm.sign σ : ℤ) : ℝ) =
      (((combinatorialFourManifold T hK oT).sign ξ : ℤ) : ℝ) := by
    rw [hsign, isPositive]
    rcases Int.units_eq_one_or ((combinatorialFourManifold T hK oT).sign ξ) with e | e <;> simp [e]
  rw [hss] at hperm
  rw [← hperm] at hdet
  obtain ⟨hP, hP'⟩ := h.velocity 1 _ htop hy
  obtain ⟨hQ, hQ'⟩ := h.velocity Complex.I _ htop hy
  have hE0 : ∀ k : Fin 5, 3 ≤ (k : ℕ) → E (σ k) 2 = 0 ∧ E (σ k) 3 = 0 := fun k hk =>
    ⟨hP _ (hout k hk), hQ _ (hout k hk)⟩
  obtain ⟨h32, h33⟩ := hE0 3 (by simp)
  obtain ⟨h42, h43⟩ := hE0 4 (by simp)
  have hsum3 : ∀ {D : Fin T.numVertices → ℝ}, (∀ v, v ∉ range p → D v = 0) →
      ∑ v, D v = D (p 0) + D (p 1) + D (p 2) := fun {D} hD => by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image p)) fun v _ hv =>
      hD v fun ⟨i, hi⟩ => hv (hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)),
      Finset.sum_image fun _ _ _ _ e => h.injective e, Fin.sum_univ_three]
  have hs2P := hsum3 hP
  have hs2Q := hsum3 hQ
  rw [((hW.bijective q _ htop hy).2.1 _).2] at hs2P
  rw [((hW.bijective q _ htop hy).2.1 _).2] at hs2Q
  have hP1 : W ξ.vertices q (ψ (0, 1)) (p 0) -
      (W ξ.vertices q (ψ (0, 1)) (p 1) + W ξ.vertices q (ψ (0, 1)) (p 2)) / 2 = 1 ∧
      √3 / 2 * (W ξ.vertices q (ψ (0, 1)) (p 1) - W ξ.vertices q (ψ (0, 1)) (p 2)) = 0 :=
    ⟨congrArg Complex.re hP', congrArg Complex.im hP'⟩
  have hQ1 : W ξ.vertices q (ψ (0, Complex.I)) (p 0) - (W ξ.vertices q (ψ (0, Complex.I)) (p 1) +
      W ξ.vertices q (ψ (0, Complex.I)) (p 2)) / 2 = 0 ∧ √3 / 2 *
      (W ξ.vertices q (ψ (0, Complex.I)) (p 1) - W ξ.vertices q (ψ (0, Complex.I)) (p 2)) = 1 :=
    ⟨congrArg Complex.re hQ', congrArg Complex.im hQ'⟩
  rw [show (Matrix.of fun k i : Fin 4 => E (σ k.succ) i).det =
      (E (σ 3) 0 * E (σ 4) 1 - E (σ 3) 1 * E (σ 4) 0) *
        (E (σ 1) 2 * E (σ 2) 3 - E (σ 1) 3 * E (σ 2) 2) by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, h32, h33, h42, h43]
    ring] at hdet
  have ep : ∀ (i : Fin 3) (z : ℂ), W ξ.vertices q (ψ (0, z)) (ξ.1 (σ (Fin.castLE (by norm_num) i)))
      = W ξ.vertices q (ψ (0, z)) (p i) := fun i z => by rw [hpσ]
  have hpos : 0 < E (σ 1) 2 * E (σ 2) 3 - E (σ 1) 3 * E (σ 2) 2 := by
    have e1 : E (σ 1) 2 = W ξ.vertices q (ψ (0, 1)) (p 1) := ep 1 1
    have e2 : E (σ 1) 3 = W ξ.vertices q (ψ (0, Complex.I)) (p 1) := ep 1 Complex.I
    have e3 : E (σ 2) 2 = W ξ.vertices q (ψ (0, 1)) (p 2) := ep 2 1
    have e4 : E (σ 2) 3 = W ξ.vertices q (ψ (0, Complex.I)) (p 2) := ep 2 Complex.I
    rw [e1, e2, e3, e4]
    have hs3' : (0 : ℝ) < √3 := by positivity
    set P1 := W ξ.vertices q (ψ (0, 1)) (p 1)
    set P2 := W ξ.vertices q (ψ (0, 1)) (p 2)
    set Q1 := W ξ.vertices q (ψ (0, Complex.I)) (p 1)
    set Q2 := W ξ.vertices q (ψ (0, Complex.I)) (p 2)
    have hP12 : P1 = -(1 / 3) ∧ P2 = -(1 / 3) := by
      have := (mul_eq_zero.1 hP1.2).resolve_left (by positivity)
      exact ⟨by linarith [hP1.1], by linarith [hP1.1]⟩
    have hQ12 : Q2 = -Q1 ∧ 0 < Q1 := by
      have h1 : Q1 + Q2 = 0 := by linarith [hQ1.1]
      refine ⟨by linarith, ?_⟩
      have := hQ1.2
      by_contra hn
      nlinarith
    rw [hP12.1, hP12.2, hQ12.1]
    linarith [hQ12.2]
  show 0 < E (σ 4) 0 * E (σ 3) 1 - E (σ 4) 1 * E (σ 3) 0
  nlinarith

end HandleCalculus.ChainMail

end
