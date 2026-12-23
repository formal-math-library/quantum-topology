import Canon.Other.Proofs.Lemmas.Skein.Finiteness.SqueezeMaps
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Ambient
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Replace
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs

/-!
# Maps of space that keep the depth

Diffeomorphisms of space that keep the depth and turn no plane parallel to that of the drawing
over. Examples squeeze one coordinate inside a box, and disjointly supported ones combine. Such
a map keeps a tangle framed as in a drawing where its strands are parallel to that plane.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The determinant of the projections of two vectors to the plane of the drawing. -/
def planeCross (v w : Space) : ℝ := v 0 * w 1 - v 1 * w 0

/-- A smooth map that keeps the depth and the orientation of the planes of constant depth. -/
structure IsPlaneMap (g : Space → Space) : Prop where
  smooth : ContDiff ℝ ∞ g
  depth : ∀ x, g x 2 = x 2
  cross_pos : ∀ x v w, v 2 = 0 → w 2 = 0 → 0 < planeCross v w →
    0 < planeCross (fderiv ℝ g x v) (fderiv ℝ g x w)

/-- The derivative of a map that keeps a coordinate keeps it. -/
lemma fderiv_apply_of_forall_apply_eq {g : Space → Space} {x : Space}
    (hg : DifferentiableAt ℝ g x) {i : Fin 3} (h : ∀ y, g y i = y i) (v : Space) :
    fderiv ℝ g x v i = v i :=
  DFunLike.congr_fun ((((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hg.hasFDerivAt).unique
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simpa using h y)))) v

/-- The identity keeps depth and orientation. -/
protected lemma IsPlaneMap.id : IsPlaneMap id :=
  ⟨contDiff_id, fun _ => rfl, fun x v w _ _ h => by simpa using h⟩

/-- Maps that keep depth and orientation compose. -/
lemma IsPlaneMap.comp {g h : Space → Space} (hg : IsPlaneMap g) (hh : IsPlaneMap h) :
    IsPlaneMap (g ∘ h) where
  smooth := hg.smooth.comp hh.smooth
  depth x := (hg.depth _).trans (hh.depth x)
  cross_pos x v w hv hw h0 := by
    rw [fderiv_comp x (hg.smooth.differentiable (by simp) _) (hh.smooth.differentiable (by simp) _)]
    have hd := fderiv_apply_of_forall_apply_eq (hh.smooth.differentiable (by simp) x) hh.depth
    exact hg.cross_pos _ _ _ ((hd v).trans hv) ((hd w).trans hw) (hh.cross_pos x v w hv hw h0)

section BoxSqueeze

/-- The cut-off of a box about the origin in the coordinates other than `j`. -/
def boxCutoff (j : Fin 3) (a b : Fin 3 → ℝ) (v : Space) : ℝ :=
  ∏ i ∈ Finset.univ.erase j, evenCutoff (a i) (b i) (v i)

/-- The squeeze of the coordinate `j` towards that of `p` inside a box about `p`. -/
def boxSqueeze (j : Fin 3) (p : Space) (a b : Fin 3 → ℝ) (t : ℝ) (x : Space) : Space :=
  p + lateralSqueeze (EuclideanSpace.proj (𝕜 := ℝ) j) (EuclideanSpace.single j 1)
    (boxCutoff j a b) (a j) (b j) t (x - p)

variable {j : Fin 3} {p : Space} {a b : Fin 3 → ℝ} {t : ℝ} {x : Space}

/-- The cut-off of a box is smooth. -/
lemma contDiff_boxCutoff : ContDiff ℝ ∞ (boxCutoff j a b) :=
  contDiff_prod fun i _ =>
    (contDiff_evenCutoff (a i) (b i)).comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- The cut-off of a box takes values from zero to one. -/
lemma boxCutoff_mem (v : Space) : 0 ≤ boxCutoff j a b v ∧ boxCutoff j a b v ≤ 1 :=
  ⟨Finset.prod_nonneg fun _ _ => (evenCutoff_mem _ _ _).1,
    Finset.prod_le_one (fun _ _ => (evenCutoff_mem _ _ _).1) fun _ _ => (evenCutoff_mem _ _ _).2⟩

/-- The cut-off of a box does not see the coordinate `j`. -/
lemma boxCutoff_add_smul (v : Space) (r : ℝ) :
    boxCutoff j a b (v + r • EuclideanSpace.single j 1) = boxCutoff j a b v :=
  Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.1 hi).1]

/-- The cut-off of a box is constant to first order in the direction `j`. -/
lemma fderiv_boxCutoff_single (v : Space) :
    fderiv ℝ (boxCutoff j a b) v (EuclideanSpace.single j 1) = 0 := by
  have h : HasDerivAt (fun r : ℝ => boxCutoff j a b (v + r • EuclideanSpace.single j 1))
      (fderiv ℝ (boxCutoff j a b) v (EuclideanSpace.single j 1)) 0 := by
    have hl : HasDerivAt (fun r : ℝ => v + r • (EuclideanSpace.single j 1 : Space))
        (EuclideanSpace.single j 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single j 1 : Space)).const_add v
    exact (contDiff_boxCutoff.differentiable (by simp) v).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl
      (by simp)
  simp only [boxCutoff_add_smul] at h
  exact h.unique (hasDerivAt_const _ _)

/-- The cut-off of a box is one inside. -/
lemma boxCutoff_eq_one (hab : ∀ i, 0 ≤ a i ∧ a i < b i) {v : Space}
    (h : ∀ i ≠ j, |v i| ≤ a i) : boxCutoff j a b v = 1 :=
  Finset.prod_eq_one fun i hi =>
    evenCutoff_of_abs_le (hab i).1 (hab i).2 (h i (Finset.mem_erase.1 hi).1)

/-- The coordinates other than `j` are kept. -/
lemma boxSqueeze_apply_ne {i : Fin 3} (h : i ≠ j) (x : Space) :
    boxSqueeze j p a b t x i = x i := by
  have := map_lateralSqueeze (ℓ := EuclideanSpace.proj (𝕜 := ℝ) j)
    (n := EuclideanSpace.single j 1) (χ := boxCutoff j a b) (c := a j) (d := b j)
    (EuclideanSpace.proj (𝕜 := ℝ) i) (by simp [h]) t (x - p)
  simp only [PiLp.proj_apply] at this
  simp [boxSqueeze, this]

/-- The squeezed coordinate. -/
lemma boxSqueeze_apply_self (x : Space) : boxSqueeze j p a b t x j =
    p j + squeezeFun (a j) (b j) (t * boxCutoff j a b (x - p)) (x j - p j) := by
  have := coord_lateralSqueeze (ℓ := EuclideanSpace.proj (𝕜 := ℝ) j)
    (n := EuclideanSpace.single j 1) (χ := boxCutoff j a b) (c := a j) (d := b j)
    (by simp) t (x - p)
  simp only [PiLp.proj_apply] at this
  simp [boxSqueeze, this]

/-- The squeeze of a box is smooth in its parameter and its point. -/
lemma contDiff_boxSqueeze :
    ContDiff ℝ ∞ fun q : ℝ × Space => boxSqueeze j p a b q.1 q.2 :=
  contDiff_const.add ((contDiff_lateralSqueeze contDiff_boxCutoff (a j) (b j)).comp
    (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)))

/-- Nothing outside the box is moved. -/
lemma boxSqueeze_eq_self (hab : ∀ i, 0 ≤ a i ∧ a i < b i) {i : Fin 3}
    (h : b i ≤ |x i - p i|) : boxSqueeze j p a b t x = x := by
  rw [boxSqueeze, lateralSqueeze_eq_self (hab j).1 (hab j).2, add_sub_cancel]
  rcases eq_or_ne i j with rfl | hij
  · exact .inr (by simpa using h)
  · exact .inl (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩)
      (evenCutoff_of_le_abs (hab i).1 (hab i).2 (by simpa using h)))

/-- Inside the smaller box the squeeze is linear. -/
lemma boxSqueeze_apply_of_inner (hab : ∀ i, 0 ≤ a i ∧ a i < b i) (h : ∀ i, |x i - p i| ≤ a i) :
    boxSqueeze j p a b t x j = p j + (1 - t) * (x j - p j) := by
  rw [boxSqueeze_apply_self, boxCutoff_eq_one hab fun i _ => by simpa using h i, mul_one,
    squeezeFun_of_abs_le (hab j).1 (hab j).2 (h j)]

/-- The distance from the middle is at most the squeezed one, up to the factor of the squeeze. -/
lemma mul_abs_le_abs_boxSqueeze (ht : 0 ≤ t) (x : Space) :
    (1 - t) * |x j - p j| ≤ |boxSqueeze j p a b t x j - p j| := by
  rw [boxSqueeze_apply_self, add_sub_cancel_left, squeezeFun, abs_mul,
    mul_comm |x j - p j|]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h1 := boxCutoff_mem (j := j) (a := a) (b := b) (x - p)
  have h2 := evenCutoff_mem (a j) (b j) (x j - p j)
  have h3 : boxCutoff j a b (x - p) * evenCutoff (a j) (b j) (x j - p j) ≤ 1 :=
    mul_le_one₀ h1.2 h2.1 h2.2
  refine le_trans ?_ (le_abs_self _)
  nlinarith [mul_nonneg h1.1 h2.1]

/-- The derivative of the squeezed coordinate. -/
lemma fderiv_boxSqueeze_apply (x v : Space) :
    fderiv ℝ (boxSqueeze j p a b t) x v j =
      (1 - t * boxCutoff j a b (x - p) * evenCutoff (a j) (b j) (x j - p j) -
          t * boxCutoff j a b (x - p) *
            ((x j - p j) * deriv (evenCutoff (a j) (b j)) (x j - p j))) * v j -
        t * (x j - p j) * evenCutoff (a j) (b j) (x j - p j) *
          fderiv ℝ (boxCutoff j a b) (x - p) v := by
  have hπ : HasFDerivAt (fun y : Space => y j - p j) (EuclideanSpace.proj (𝕜 := ℝ) j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.sub_const _
  have hχ : HasFDerivAt (fun y : Space => boxCutoff j a b (y - p))
      (fderiv ℝ (boxCutoff j a b) (x - p)) x := by
    exact (contDiff_boxCutoff.differentiable (by simp) (x - p)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const p)
  have he := (((contDiff_evenCutoff (a j) (b j)).differentiable (by simp)
    (x j - p j)).hasDerivAt).comp_hasFDerivAt x hπ
  have hR := (hπ.fun_mul (((hχ.fun_mul he).const_mul t).const_sub 1)).const_add (p j)
  have hg : HasFDerivAt (boxSqueeze j p a b t) (fderiv ℝ (boxSqueeze j p a b t) x) x :=
    ((contDiff_boxSqueeze.comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x).hasFDerivAt
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x hg).unique
    (hR.congr_of_eventuallyEq (Eventually.of_forall fun y => by
      simp only [comp_apply, PiLp.proj_apply, boxSqueeze_apply_self, squeezeFun]
      ring))
  have hv := DFunLike.congr_fun h v
  simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply] at hv
  rw [hv]
  simp
  ring

/-- The slope of the squeezed coordinate in its own direction is positive. -/
lemma boxSqueeze_slope_pos (hab : ∀ i, 0 ≤ a i ∧ a i < b i) (ht : 0 ≤ t) (ht' : t < 1)
    (x : Space) :
    0 < fderiv ℝ (boxSqueeze j p a b t) x (EuclideanSpace.single j 1) j := by
  rw [fderiv_boxSqueeze_apply, fderiv_boxCutoff_single]
  have h1 := boxCutoff_mem (j := j) (a := a) (b := b) (x - p)
  simpa using deriv_squeezeFun_pos (hab j).1 (hab j).2 (mul_nonneg ht h1.1)
    ((mul_le_of_le_one_right ht h1.2).trans_lt ht') (x j - p j)

/-- Where the cut-off of the box is one, the squeezed coordinate has its own rate only. -/
lemma fderiv_boxSqueeze_of_cutoff (hab : ∀ i, 0 ≤ a i ∧ a i < b i)
    (h : ∀ i ≠ j, |x i - p i| ≤ a i) (v : Space) :
    fderiv ℝ (boxSqueeze j p a b t) x v j =
      fderiv ℝ (boxSqueeze j p a b t) x (EuclideanSpace.single j 1) j * v j := by
  have h0 : fderiv ℝ (boxCutoff j a b) (x - p) = 0 :=
    IsLocalMax.fderiv_eq_zero <| Eventually.of_forall fun y =>
      (boxCutoff_mem y).2.trans (boxCutoff_eq_one hab fun i hi => by simpa using h i hi).ge
  rw [fderiv_boxSqueeze_apply, fderiv_boxSqueeze_apply, h0]
  simp

/-- A squeeze parallel to the plane of the drawing keeps depth and orientation. -/
lemma isPlaneMap_boxSqueeze (hj : j ≠ 2) (hab : ∀ i, 0 ≤ a i ∧ a i < b i) (ht : 0 ≤ t)
    (ht' : t < 1) : IsPlaneMap (boxSqueeze j p a b t) := by
  have hs : ContDiff ℝ ∞ (boxSqueeze j p a b t) :=
    contDiff_boxSqueeze.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨hs, boxSqueeze_apply_ne hj.symm, fun x v w hv hw h => ?_⟩
  set L := fderiv ℝ (boxSqueeze j p a b t) x
  have hne : ∀ i ≠ j, ∀ u, L u i = u i := fun i hi u =>
    fderiv_apply_of_forall_apply_eq (hs.differentiable (by simp) x) (boxSqueeze_apply_ne hi) u
  have hlin : ∀ u : Space, u 2 = 0 → L u j =
      u 0 * L (EuclideanSpace.single 0 1) j + u 1 * L (EuclideanSpace.single 1 1) j := fun u hu =>
          by
    have : u = u 0 • EuclideanSpace.single 0 1 + u 1 • EuclideanSpace.single 1 1 := by
      ext i
      fin_cases i <;> simp [hu]
    conv_lhs => rw [this, map_add, map_smul, map_smul]
    simp
  have hpos : 0 < L (EuclideanSpace.single j 1) j := boxSqueeze_slope_pos hab ht ht' x
  unfold planeCross at h ⊢
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · rw [hne 1 (by decide) v, hne 1 (by decide) w, hlin v hv, hlin w hw]
    nlinarith [mul_pos hpos h]
  · rw [hne 0 (by decide) v, hne 0 (by decide) w, hlin v hv, hlin w hw]
    nlinarith [mul_pos hpos h]

/-- The squeeze of a box is isotopic to the identity inside every set containing the box. -/
theorem isIsotopicToIdIn_boxSqueeze (hab : ∀ i, 0 ≤ a i ∧ a i < b i) (ht : 0 ≤ t) (ht' : t < 1)
    {U : Set Space} (hU : {x : Space | ∀ i, |x i - p i| ≤ b i} ⊆ U) :
    IsIsotopicToIdIn (𝓡 3) U (boxSqueeze j p a b t) := by
  set C : Set Space := {x : Space | ∀ i, |x i - p i| ≤ b i}
  have hC : IsCompact C := by
    rw [show C = (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph ⁻¹'
        univ.pi fun i => Icc (p i - b i) (p i + b i) by
      ext x
      simp only [mem_preimage, mem_univ_pi, mem_Icc]
      show (∀ i, |x i - p i| ≤ b i) ↔ ∀ i, p i - b i ≤ x i ∧ x i ≤ p i + b i
      refine forall_congr' fun i => ?_
      rw [abs_le]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]]
    exact (Homeomorph.isCompact_preimage _).2 (isCompact_univ_pi fun _ => isCompact_Icc)
  set φ : ℝ → Space → Space := fun s => boxSqueeze j p a b (Real.smoothTransition s * t)
  have hts : ∀ s, 0 ≤ Real.smoothTransition s * t ∧ Real.smoothTransition s * t < 1 := fun s =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg s) ht,
      (mul_le_of_le_one_left ht (Real.smoothTransition.le_one s)).trans_lt ht'⟩
  have hts' : ContDiff ℝ ∞ fun q : ℝ × Space => (Real.smoothTransition q.1 * t, q.2) :=
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).prodMk contDiff_snd
  have hφ : ContDiff ℝ ∞ fun q : ℝ × Space => φ q.1 q.2 := by
    have h := (contDiff_boxSqueeze (j := j) (p := p) (a := a) (b := b)).comp hts'
    simpa only [φ, comp_def] using h
  have hout : ∀ s, ∀ q ∉ C, φ s q = q := fun s q hq => by
    simp only [C, mem_ofPred_eq, not_forall, not_le] at hq
    obtain ⟨i, hi⟩ := hq
    exact boxSqueeze_eq_self hab hi.le
  have hd : ∀ s q, Injective (fderiv ℝ (φ s) q) := fun s q => by
    have hs : DifferentiableAt ℝ (φ s) q :=
      (hφ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) q
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hne : ∀ i ≠ j, v i = 0 := fun i hi => by
      rw [← fderiv_apply_of_forall_apply_eq hs (boxSqueeze_apply_ne hi) v, hv]
      rfl
    have hv' : v = v j • EuclideanSpace.single j 1 := by
      ext i
      rcases eq_or_ne i j with rfl | hi <;> simp [*]
    rw [hv', map_smul] at hv
    rcases smul_eq_zero.1 hv with h | h
    · rw [hv', h, zero_smul]
    · exact absurd (by rw [h]; rfl) (boxSqueeze_slope_pos hab (hts s).1 (hts s).2 q).ne'
  have hinj : ∀ s, Injective (φ s) := fun s x y h => by
    have := injective_lateralSqueeze (hab j).1 (hab j).2 (by simp) boxCutoff_add_smul
      (fun q => ⟨mul_nonneg (hts s).1 (boxCutoff_mem q).1,
        (mul_le_of_le_one_right (hts s).1 (boxCutoff_mem q).2).trans_lt (hts s).2⟩)
      (add_left_cancel (a := p) h)
    exact sub_left_inj.1 this
  obtain ⟨ψ, hψ, hψφ, hφψ⟩ := exists_inverse_family hφ (fun s => ⟨hinj s,
    surjective_of_eq_id_outside (hφ.comp (contDiff_const.prodMk contDiff_id)) (hd s) hC
      (hout s)⟩) hd
  have h := isIsotopicToIdIn_extendById (e := (id : Space → Space)) (U := U)
    (Diffeomorph.refl (𝓡 3) Space ∞).isLocalDiffeomorph (C := C) (by rwa [image_id]) hφ hψ hψφ
    hφψ (fun q => by simp [φ, boxSqueeze, lateralSqueeze, squeezeFun])
    (fun s x y h => by rw [show x = y from h]) (fun s x y h => by rw [show x = y from h]) hout
    (by rwa [image_id])
  convert h using 1
  funext x
  show _ = extendById id (φ 1) (id x)
  rw [extendById_apply injective_id]
  simp [φ]

end BoxSqueeze

/-- Maps supported in disjoint sets combine to one that agrees with each on its set. -/
theorem exists_combined_planeMap {n : ℕ} {W : Fin n → Set Space} {g : Fin n → Space → Space}
    (hg : ∀ c, IsIsotopicToIdIn (𝓡 3) (W c) (g c)) (hp : ∀ c, IsPlaneMap (g c))
    (hd : Pairwise fun c c' => Disjoint (W c) (W c')) :
    ∃ h, IsIsotopicToIdIn (𝓡 3) (⋃ c, W c) h ∧ IsPlaneMap h ∧ ∀ c, EqOn h (g c) (W c) := by
  suffices key : ∀ s : Finset (Fin n), ∃ h, IsIsotopicToIdIn (𝓡 3) (⋃ c, W c) h ∧ IsPlaneMap h ∧
      (∀ c ∈ s, EqOn h (g c) (W c)) ∧ ∀ c ∉ s, EqOn h id (W c) by
    obtain ⟨h, h1, h2, h3, -⟩ := key Finset.univ
    exact ⟨h, h1, h2, fun c => h3 c (Finset.mem_univ c)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id, .id, .id, by simp, fun _ _ _ _ => rfl⟩
  | @insert a s ha ih =>
    obtain ⟨h, h1, h2, h3, h4⟩ := ih
    refine ⟨h ∘ g a, h1.comp ((hg a).mono (subset_iUnion W a)), h2.comp (hp a),
      fun c hc x hx => ?_, fun c hc x hx => ?_⟩
    · rcases eq_or_ne c a with rfl | hca
      · exact h4 c ha ((hg c).mapsTo hx)
      · show h (g a x) = _
        rw [(hg a).apply_of_notMem (disjoint_left.1 (hd hca) hx)]
        exact h3 c ((Finset.mem_insert.1 hc).resolve_left hca) hx
    · simp only [Finset.mem_insert, not_or] at hc
      show h (g a x) = x
      rw [(hg a).apply_of_notMem (disjoint_left.1 (hd hc.1) hx)]
      exact h4 c hc.2 hx

section Moved

variable {G : Tangle κ Coupon} {U : Set Space} {g : Space → Space}

/-- The velocity of a moved strand. -/
lemma speed_moved (hg : IsIsotopicToIdIn (𝓡 3) U g) (e : G.Strand) {t : ℝ}
    (ht : t ∈ G.domain e) :
    speed (moved G hg) e t = fderiv ℝ g (G.curve e t) (speed G e t) := by
  refine (G.velocity_map _ _ _ e ht).trans ?_
  rw [mfderiv_eq_fderiv]
  rfl

/-- The framing of a moved strand. -/
lemma framing_moved (hg : IsIsotopicToIdIn (𝓡 3) U g) (e : G.Strand) (t : ℝ) :
    framing (moved G hg) e t = fderiv ℝ g (G.curve e t) (framing G e t) := by
  rcases e with i | i <;>
  · show (mfderiv (𝓡 3) (𝓡 3) g _ _ : Space) = _
    rw [mfderiv_eq_fderiv]
    rfl

/-- The core of a moved strand. -/
lemma curve_moved (hg : IsIsotopicToIdIn (𝓡 3) U g) (e : G.Strand) (t : ℝ) :
    (moved G hg).curve e t = g (G.curve e t) := by
  rcases e with i | i <;> rfl

/-- Keeping the depth keeps planar ends. -/
lemma HasPlanarEnds.moved (h : HasPlanarEnds G) (hg : IsIsotopicToIdIn (𝓡 3) U g)
    (hd : ∀ x, g x 2 = x 2) : HasPlanarEnds (RibbonTangle.moved G hg) := by
  intro i b hb
  obtain ⟨η, hη, h'⟩ := h i b hb
  refine ⟨η, hη, fun t ht htb => ?_⟩
  show g (G.edge i t).proj 2 = g (G.edge i _).proj 2
  rw [hd, hd]
  exact h' t ht htb

/-- A plane map keeps the framing of a drawing if it moves only strands of constant depth. -/
lemma IsLeftFramed.moved (h : IsLeftFramed G) (hg : IsIsotopicToIdIn (𝓡 3) U g)
    (hp : IsPlaneMap g)
    (hflat : ∀ e, ∀ t ∈ G.domain e, speed G e t 2 = 0 ∨ g =ᶠ[𝓝 (G.curve e t)] id) :
    IsLeftFramed (RibbonTangle.moved G hg) := by
  intro e t ht
  obtain ⟨h2, hc⟩ := h e t ht
  change framing G e t 2 = 0 at h2
  change 0 < planeCross (speed G e t) (framing G e t) at hc
  refine ⟨?_, ?_⟩
  · show framing (RibbonTangle.moved G hg) e t 2 = 0
    rw [framing_moved (G := G) hg e t,
      fderiv_apply_of_forall_apply_eq (hp.smooth.differentiable (by simp) _) hp.depth, h2]
  show 0 < planeCross (speed (RibbonTangle.moved G hg) e t)
    (framing (RibbonTangle.moved G hg) e t)
  rw [speed_moved (G := G) hg e ht, framing_moved (G := G) hg e t]
  rcases hflat e t ht with hv | hid
  · exact hp.cross_pos _ _ _ hv h2 hc
  · rw [hid.fderiv_eq, fderiv_id]
    exact hc

end Moved

end Canon.Skein.RibbonTangle
