import Canon.Other.Proofs.Lemmas.StableHomotopy.ContractionEquiv
import Canon.Other.Proofs.Lemmas.StableHomotopy.Equator
import Canon.Other.Proofs.Lemmas.StableHomotopy.PlainNormalMap
import Canon.Other.Proofs.StableHomotopy.SpherePartition
import Canon.Other.Proofs.StableHomotopy.SymmetryType.TimeReversal

/-!
# The model of the spectrum of the equator

Over the coordinates of the sphere take the group of those other than `s = n - 1` times the signs,
with the elements of sign one that fix the normal. Its spectrum, with the reflection at `s`, maps
to the target of the sphere; contracting `s` gives the twist of the model of the `n - 1` coordinates
in which the spheres orthogonal to `s` live. Both models are compatible with the span of the
splitting.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory

namespace ThomDatum

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : ThomDatum ι) {Q : Type} [Group Q] [Finite Q]

/-- Translation by an element that commutes with the whole group, as a map of spectra. -/
def centralHom (g : D.K) (hg : ∀ k, Commute g k) : D.madsenTillmann ⟶ D.madsenTillmann where
  app q := ⟨Quotient.map (g • ·) (fun a b h => by
      rcases h with ⟨ha, hb⟩ | ⟨k, hk, rfl⟩
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr ⟨k, hk, by rw [← mul_smul, ← mul_smul, (hg k).eq]⟩),
    (D.continuous_smul_point g).quotient_map' _⟩
  map_base _ := Quotient.sound (Or.inl ⟨rfl, rfl⟩)
  comm q t x := by
    induction x using Quotient.inductionOn with
    | _ a => exact congrArg (Quotient.mk _) (D.smul_suspendPoint g t a).symm

/-- The spectrum with the action of a central subgroup. -/
def centralSpectrum (χ : Q →* D.K) (hχ : ∀ x k, Commute (χ x) k) : BorelSpectrum Q where
  V := D.madsenTillmann
  ρ :=
    { toFun := fun x => D.centralHom (χ x) (hχ x)
      map_one' := Spectrum.Hom.ext (funext fun q => ContinuousMap.ext fun z => by
        induction z using Quotient.inductionOn with
        | _ a => exact congrArg (Quotient.mk _) (by simp))
      map_mul' := fun x y => Spectrum.Hom.ext (funext fun q => ContinuousMap.ext fun z => by
        induction z using Quotient.inductionOn with
        | _ a => exact congrArg (Quotient.mk _) (by simp [mul_smul])) }

/-- A translate of a point and the translate of its image by an element with the same class modulo
`N` have one image. -/
theorem Map.class_point_smul {ι' : Type} [Fintype ι'] [DecidableEq ι'] {D : ThomDatum ι}
    {D' : ThomDatum ι'} (F : D.Map D') {k : D.K} {g : D'.K} (h : g * (F.hom k)⁻¹ ∈ D'.N) {q : ℕ}
    (b : D.Point q) :
    (Quotient.mk _ (F.point (k • b)) : D'.ThomSpace q) = Quotient.mk _ (g • F.point b) :=
  Quotient.sound (Or.inr ⟨_, h, by rw [F.point_smul, ← mul_smul, inv_mul_cancel_right]⟩)

/-- An element over `A ⊕ ε` whose image is in `N` turns the contracted loops by `ε`. -/
theorem Contraction.class_point_smul {ι' : Type} [Fintype ι'] [DecidableEq ι'] {D : ThomDatum ι}
    {D' : ThomDatum ι'} (C : D.Contraction D') {g : D.K} {ε : ℤˣ} (h : C.Scales g ε)
    (hg : C.hom g ∈ D'.N) {q : ℕ} (a : D.Point q) (t : unitInterval) :
    (Quotient.mk _ (C.point (g • a, t)) : D'.ThomSpace (1 + q)) =
      Quotient.mk _ (C.point (a, Contraction.turn ε t)) :=
  (Quotient.sound (Or.inr ⟨_, hg, (C.point_smul h a t).symm⟩)).symm

end ThomDatum

/-- The inverse of `signToTwo`. -/
def twoToSign : TwoGroup →* ℤˣ :=
  (MulEquiv.ofBijective signToTwo ⟨signToTwo_injective, signToTwo_surjective⟩).symm.toMonoidHom

theorem signToTwo_twoToSign (g : TwoGroup) : signToTwo (twoToSign g) = g :=
  (MulEquiv.ofBijective signToTwo ⟨signToTwo_injective, signToTwo_surjective⟩).apply_symm_apply g

theorem twoToSign_eq_one_iff (g : TwoGroup) : twoToSign g = 1 ↔ g.toAdd = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← signToTwo_twoToSign g, h, map_one]
    rfl
  · rw [show g = 1 from Multiplicative.toAdd.injective h, map_one]

namespace StableSymmetryType

variable (P : StableSymmetryType)

/-- With time reversal every unit vector of a set of positive coordinates is a row of a matrix of
its group, also if the set has one element. -/
theorem exists_pullback_row_of_timeReversal {T : Finset ℕ} {a : T} (ha : 0 < (a : ℕ))
    (h : (∃ b : T, a ≠ b) ∨ P.HasTimeReversal) (u : T → ℝ) (hu : ∑ j, u j ^ 2 = 1) :
    ∃ g : P.pullback T, ∀ j, (P.pullbackRho T g).1 a j = u j := by
  by_cases hb : ∃ b : T, a ≠ b
  · obtain ⟨b, hb⟩ := hb
    exact P.exists_pullback_row_of_ne hb u hu
  simp only [not_exists, not_not] at hb
  have hu' : u a = 1 ∨ u a = -1 := by
    rw [Fintype.sum_eq_single a fun b hb' => absurd (hb b).symm hb'] at hu
    exact sq_eq_one_iff.1 hu
  rcases hu' with hu' | hu'
  · exact ⟨1, fun j => by rw [← hb j]; simpa using hu'.symm⟩
  let l := bound T
  have hl : (a : ℕ) < l := lt_bound a.2
  have h1 : 1 ≤ l := by omega
  obtain ⟨r, hr⟩ := h.resolve_left (fun ⟨b, hb'⟩ => hb' (hb b))
    ⟨-1, (Matrix.mem_orthogonalGroup_iff _ ℝ).2 (by simp)⟩
  obtain ⟨y, hy⟩ := P.specialOrthogonal_le_range l ⟨doubleFlip 0 (a : ℕ),
      (Matrix.mem_orthogonalGroup_iff _ ℝ).2 (by
        rw [doubleFlip, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
          ← Matrix.diagonal_one]
        congr 1
        funext i
        split_ifs <;> norm_num)⟩ (det_doubleFlip (by omega) (by omega) hl)
  have e : P.matrix l (P.incl h1 r * y) =
      Matrix.diagonal fun i : Fin l => if (i : ℕ) = a then -1 else 1 := by
    have hy' : P.matrix l y = doubleFlip 0 (a : ℕ) := congrArg Subtype.val hy
    have hr' : P.matrix 1 r = -1 := congrArg Subtype.val hr
    have he : P.matrix l (P.incl h1 r) =
        Matrix.diagonal fun i : Fin l => if (i : ℕ) = 0 then -1 else 1 := by
      rw [P.matrix_incl, hr']
      ext i j
      rcases eq_or_ne i j with rfl | hij
      · by_cases hi : (i : ℕ) = 0 <;> simp [extendMatrix, hi]
      · have : ¬((i : ℕ) < 1 ∧ (j : ℕ) < 1) := fun e => hij (Fin.ext (by omega))
        rw [extendMatrix, dif_neg this]
        simp [hij]
    rw [matrix_mul, he, hy', doubleFlip, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : (i : ℕ) = 0
    · have hne : (0 : ℕ) ≠ a := by omega
      simp [hi, hne]
    · simp [hi]
  refine ⟨⟨P.incl h1 r * y, fun i j hij => ?_⟩, fun j => ?_⟩
  · rw [e]
    rcases eq_or_ne i j with rfl | hne
    · have : (i : ℕ) ≠ a := fun e' => hij.elim (fun h => h (e'.symm ▸ a.2)) fun h =>
        h (e'.symm ▸ a.2)
      simp [this]
    · simp [hne]
  · rw [← hb j, hu']
    change P.matrix l (P.incl h1 r * y) _ _ = _
    rw [e]
    simp

variable {P} {n : ℕ} (hn : 0 < n)

theorem disjoint_equatorCoords (n : ℕ) : Disjoint (equatorCoords n) (auxiliary n) :=
  Finset.disjoint_of_subset_left (Finset.erase_subset _ _) (disjoint_stageCoords n 1)

theorem normal_mem_equatorCoords (n : ℕ) : n + 3 ∈ equatorCoords n :=
  Finset.mem_erase.2 ⟨by omega, last_mem_sphereCoords n⟩

/-- The normal coordinate, among those other than the reflected one. -/
def equatorNormal (n : ℕ) : equatorCoords n := ⟨n + 3, normal_mem_equatorCoords n⟩

theorem range_erase_subset_equatorCoords (n : ℕ) :
    (Finset.range n).erase (n - 1) ⊆ equatorCoords n :=
  Finset.erase_subset_erase _ (range_subset_stageCoords n 1)

include hn in
theorem notMem_range_erase_iff (x : equatorCoords n) :
    (x : ℕ) ∉ (Finset.range n).erase (n - 1) ↔ x = equatorNormal n := by
  obtain ⟨x, hx⟩ := x
  simp only [Finset.mem_erase, stageCoords, Finset.mem_union, Finset.mem_range,
    Finset.mem_Ico] at hx
  simp only [Finset.mem_erase, Finset.mem_range]
  refine ⟨fun h => Subtype.ext ?_, fun e => ?_⟩
  · change x = n + 3
    omega
  · have e' : x = n + 3 := congrArg Subtype.val e
    omega

variable (P) in
include hn in
theorem exists_equator_row (h₁ : n = 1 → P.HasTimeReversal) (u : equatorCoords n → ℝ)
    (hu : ∑ j, u j ^ 2 = 1) :
    ∃ g : P.pullback (equatorCoords n),
      ∀ j, (P.pullbackRho (equatorCoords n) g).1 (equatorNormal n) j = u j := by
  refine P.exists_pullback_row_of_timeReversal (by simp [equatorNormal]) ?_ u hu
  by_cases h : n = 1
  · exact Or.inr (h₁ h)
  · refine Or.inl ⟨⟨0, Finset.mem_erase.2 ⟨by omega, ?_⟩⟩, fun e => ?_⟩
    · simp [stageCoords, hn]
    · exact absurd (congrArg Subtype.val e) (by simp [equatorNormal])

variable (P) in
/-- The spheres orthogonal to the reflected coordinate: `H` of the other coordinates is transitive
on their directions. -/
abbrev equatorFibration (h₁ : n = 1 → P.HasTimeReversal) :
    (P.plainNormalDatum (equatorCoords n) (equatorNormal n)).SphereFibration where
  last := equatorNormal n
  group := ⊤
  isClosed_group := isClosed_univ
  mem_N _ := ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  exists_row u hu := (P.exists_equator_row hn h₁ u hu).imp fun _ h => ⟨trivial, h⟩

variable (P) in
include hn in
/-- The spectrum of `n - 1` coordinates in the model of the equator. -/
theorem stableEquivalences_equatorNormalMap (h₁ : n = 1 → P.HasTimeReversal) :
    stableEquivalences (P.plainNormalMap (range_erase_subset_equatorCoords n)
      (c := equatorNormal n) ((notMem_range_erase_iff hn _).2 rfl)).spectrumMap := by
  refine P.stableEquivalences_plainNormalMap (disjoint_equatorCoords n) _
    (notMem_range_erase_iff hn) ?_
  by_cases h : n = 1
  · obtain ⟨u, hu⟩ := P.exists_equator_row hn h₁
      (fun j => if equatorNormal n = j then -1 else 0) (by simp [apply_ite (· ^ 2)])
    exact Or.inr ⟨u, by simpa using hu (equatorNormal n)⟩
  · exact Or.inl ⟨0, Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 hn⟩⟩

namespace Splitting

variable (σ : P.Splitting (n - 1) n (disjoint_last_auxiliary hn))

/-- The group of the coordinates other than `n - 1` times the signs over the coordinates of the
sphere, with what lands in the stabiliser of the normal. -/
abbrev equatorDatum : ThomDatum (sphereCoords n) where
  K := P.pullback (equatorCoords n) × ℤˣ
  ρ := (σ.boundaryDatum (disjoint_stageCoords n 1) (last_mem_stageCoords hn 1)).ρ
  continuous_ρ :=
    (σ.boundaryDatum (disjoint_stageCoords n 1) (last_mem_stageCoords hn 1)).continuous_ρ
  N := (P.sphereDatum n).N.comap
    (σ.prodHom (disjoint_stageCoords n 1) (last_mem_stageCoords hn 1))
  isClosed_N := (P.sphereDatum n).isClosed_N.preimage (σ.continuous_prodHom _ _)

theorem snd_eq_one_of_mem_equatorDatum {x : (σ.equatorDatum hn).K}
    (hx : x ∈ (σ.equatorDatum hn).N) : x.2 = 1 :=
  (σ.sign_prodHom _ _ x).symm.trans hx.1

theorem mem_equatorDatum_iff (g : P.pullback (equatorCoords n)) :
    (g, (1 : ℤˣ)) ∈ (σ.equatorDatum hn).N ↔
      g ∈ (P.plainNormalDatum (equatorCoords n) (equatorNormal n)).N := by
  obtain ⟨h1, h2⟩ := σ.extendsMatrix_boundary (disjoint_stageCoords n 1)
    (last_mem_stageCoords hn 1) (g, 1) rfl
  have e : sphereNormal n = coordIncl ((sphereCoords n).erase_subset (n - 1)) (equatorNormal n) :=
    Subtype.ext rfl
  refine ⟨fun h j => ?_, fun h => ⟨σ.sign_prodHom _ _ _, fun j => ?_⟩⟩
  · rw [← h1, ← e, h.2 (coordIncl ((sphereCoords n).erase_subset (n - 1)) j)]
    simp [e]
  · rcases coord_cases (S := sphereCoords n) (s := n - 1) j with hj | ⟨i, rfl⟩
    · refine h2 _ _ (Or.inr fun ⟨i, hi⟩ => (Finset.mem_erase.1 i.2).1 ?_)
      exact (congrArg Subtype.val hi).trans hj
    · rw [e, h1, h i]
      simp

/-- The sign as an element of the equator's group. -/
def equatorReflection : TwoGroup →* (σ.equatorDatum hn).K :=
  (MonoidHom.inr _ _).comp twoToSign

theorem commute_equatorReflection (g : TwoGroup) (k : (σ.equatorDatum hn).K) :
    Commute (σ.equatorReflection hn g) k :=
  Prod.ext ((one_mul _).trans (mul_one _).symm) (mul_comm _ _)

/-- The spectrum of the equator's group with the reflection at `n - 1`. -/
def equatorModel : BorelSpectrum TwoGroup :=
  (σ.equatorDatum hn).centralSpectrum (σ.equatorReflection hn) (σ.commute_equatorReflection hn)

/-- The inclusion into the group of the sphere. -/
abbrev equatorDatumMap : (σ.equatorDatum hn).Map (P.sphereDatum n) where
  coord := Function.Embedding.refl _
  hom := σ.prodHom (disjoint_stageCoords n 1) (last_mem_stageCoords hn 1)
  continuous_hom := σ.continuous_prodHom _ _
  mem_N _ hx := hx
  extendsMatrix _ := ⟨fun _ _ => rfl, fun _ _ h => absurd h (by simp)⟩

theorem prodHom_equatorReflection (g : TwoGroup) :
    σ.prodHom (disjoint_stageCoords n 1) (last_mem_stageCoords hn 1)
        (σ.equatorReflection hn g) =
      σ.signHom (last_mem_stageCoords hn 1) (twoToSign g) := by
  simp [prodHom, equatorReflection]

/-- The map of the equator's model to the target of the sphere. -/
def equatorToTarget :
    σ.equatorModel hn ⟶ (P.sphereFibration n hn).borelTarget (σ.sphereSymmetry hn) where
  hom := (σ.equatorDatumMap hn).spectrumMap
  comm g := Spectrum.Hom.ext (funext fun q => ContinuousMap.ext fun x => by
    induction x using Quotient.inductionOn with
    | _ b =>
      refine (σ.equatorDatumMap hn).class_point_smul ?_ b
      erw [σ.prodHom_equatorReflection hn g, mul_inv_cancel]
      exact one_mem _)

/-- The inclusion of the boundary data. -/
abbrev boundaryEquatorMap :
    (σ.boundaryDatum (disjoint_range_auxiliary n) (last_mem_range hn)).Map (σ.equatorDatum hn) where
  coord := coordIncl (range_subset_stageCoords n 1)
  hom := (P.pullbackMap (range_erase_subset_equatorCoords n)).prodMap (MonoidHom.id _)
  continuous_hom := (σ.boundaryDatumMap (disjoint_range_auxiliary n) (disjoint_stageCoords n 1)
    (last_mem_range hn) (last_mem_stageCoords hn 1) (range_subset_stageCoords n 1)).continuous_hom
  mem_N x hx := by
    change σ.prodHom _ _ (P.pullbackMap (range_erase_subset_equatorCoords n) x.1, x.2) ∈
      (P.sphereDatum n).N
    have e := σ.prodHom_extendedMap (disjoint_range_auxiliary n) (last_mem_range hn)
      (disjoint_stageCoords n 1) (range_subset_stageCoords n 1) x
    exact e ▸ sphereDatumMap.mem_N _
      ((σ.bulkDatumMap (disjoint_range_auxiliary n) (last_mem_range hn)).mem_N x hx)
  extendsMatrix := (σ.boundaryDatumMap (disjoint_range_auxiliary n) (disjoint_stageCoords n 1)
    (last_mem_range hn) (last_mem_stageCoords hn 1) (range_subset_stageCoords n 1)).extendsMatrix

/-- The map of the boundary spectrum to the equator's model. -/
def boundaryToEquator : (σ.theorySpan hn).boundary ⟶ σ.equatorModel hn where
  hom := (σ.boundaryEquatorMap hn).spectrumMap
  comm g := Spectrum.Hom.ext (funext fun q => ContinuousMap.ext fun x => by
    induction x using Quotient.inductionOn with
    | _ b =>
      refine (σ.boundaryEquatorMap hn).class_point_smul ?_ b
      generalize hk₀ : Function.surjInv _ g = k₀
      have hk : signToTwo k₀.2 = g :=
        hk₀ ▸ Function.surjInv_eq
          (f := signToTwo.comp (MonoidHom.snd (P.pullback ((Finset.range n).erase (n - 1))) ℤˣ))
          (signToTwo_surjective.comp Prod.snd_surjective) g
      have he : σ.equatorReflection hn g * ((σ.boundaryEquatorMap hn).hom k₀)⁻¹ =
          (σ.boundaryEquatorMap hn).hom (k₀.1⁻¹, 1) := by
        refine Prod.ext (by simp [equatorReflection]) ?_
        change twoToSign g * k₀.2⁻¹ = 1
        rw [mul_inv_eq_one]
        exact signToTwo_injective ((signToTwo_twoToSign g).trans hk.symm)
      erw [he]
      exact (σ.boundaryEquatorMap hn).mem_N (k₀.1⁻¹, 1) (by simp))

theorem boundaryToEquator_comp_equatorToTarget :
    σ.boundaryToEquator hn ≫ σ.equatorToTarget hn =
      (σ.theorySpan hn).incl ≫ σ.toSphereTarget hn := by
  refine Action.Hom.ext ?_
  refine ((σ.boundaryEquatorMap hn).spectrumMap_comp (σ.equatorDatumMap hn)
    { coord := coordIncl (range_subset_stageCoords n 1)
      hom := (P.extendedMap n (range_subset_stageCoords n 1)).comp
        (σ.prodHom (disjoint_range_auxiliary n) (last_mem_range hn))
      continuous_hom := (P.continuous_extendedMap n (range_subset_stageCoords n 1)).comp
        (σ.continuous_prodHom (disjoint_range_auxiliary n) (last_mem_range hn))
      mem_N := fun x hx => sphereDatumMap.mem_N _
        ((σ.bulkDatumMap (disjoint_range_auxiliary n) (last_mem_range hn)).mem_N x hx)
      extendsMatrix := fun x => P.extendsMatrix_extendedMap (range_subset_stageCoords n 1)
        (disjoint_range_auxiliary n) (disjoint_stageCoords n 1) _ }
    (fun _ => rfl) fun x => σ.prodHom_extendedMap (disjoint_range_auxiliary n) (last_mem_range hn)
      (disjoint_stageCoords n 1) (range_subset_stageCoords n 1) x).trans ?_
  exact ((σ.bulkDatumMap (disjoint_range_auxiliary n) (last_mem_range hn)).spectrumMap_comp
    sphereDatumMap _ (fun _ => rfl) fun _ => rfl).symm

/-- The contraction of the reflected coordinate. -/
abbrev equatorContraction : (σ.equatorDatum hn).Contraction
    (P.plainNormalDatum (equatorCoords n) (equatorNormal n)) where
  coord := coordIncl ((sphereCoords n).erase_subset (n - 1))
  special := equatorAxis hn
  coord_ne i h := (Finset.mem_erase.1 i.2).1 (congrArg Subtype.val h)
  exists_coord i h := (coord_cases i).resolve_left fun e => h (Subtype.ext e)
  hom := MonoidHom.fst _ _
  continuous_hom := continuous_fst
  mem_N x hx := (σ.mem_equatorDatum_iff hn x.1).1 (by
    rwa [← σ.snd_eq_one_of_mem_equatorDatum hn hx])
  extendsMatrix x hx :=
    σ.extendsMatrix_boundary _ _ x (σ.snd_eq_one_of_mem_equatorDatum hn hx)

theorem equatorContraction_scales (x : (σ.equatorDatum hn).K) :
    (σ.equatorContraction hn).Scales x x.2 :=
  σ.scales (disjoint_stageCoords n 1) (last_mem_stageCoords hn 1) x

/-- The contraction as an equivariant map to the twist. -/
def equatorToTwist : σ.equatorModel hn ⟶ gammaTwistFunctor.obj
    (P.plainNormalDatum (equatorCoords n) (equatorNormal n)).madsenTillmann where
  hom := (σ.equatorContraction hn).spectrumMap
  comm g := Spectrum.Hom.ext (funext fun q => ContinuousMap.ext fun x => by
    induction x using Quotient.inductionOn with
    | _ b =>
      refine Path.ext (funext fun t => ?_)
      refine ((σ.equatorContraction hn).class_point_smul (σ.equatorContraction_scales hn _)
        (one_mem _) b t).trans ?_
      erw [gammaTwist_trivialBorel_ρ]
      unfold reflectLoop
      by_cases h : g.toAdd = 0
      · have e : twoToSign g = 1 := (twoToSign_eq_one_iff g).2 h
        simp only [h, if_true]
        simp [ThomDatum.Contraction.turn, equatorReflection, e]
        rfl
      · have e : twoToSign g ≠ 1 := fun e => h ((twoToSign_eq_one_iff g).1 e)
        simp only [h, if_false]
        simp [ThomDatum.Contraction.turn, equatorReflection, e]
        rfl)

theorem borelEquivalences_equatorToTwist :
    borelEquivalences TwoGroup (σ.equatorToTwist hn) :=
  ThomDatum.Contraction.Section.stableEquivalences_spectrumMap
    { hom := MonoidHom.inl _ _
      continuous_hom := continuous_id.prodMk continuous_const
      hom_hom := fun _ => rfl
      mem_N := fun g hg => (σ.mem_equatorDatum_iff hn g).2 hg
      hom_hom_of_mem := fun _ hx => Prod.ext rfl (σ.snd_eq_one_of_mem_equatorDatum hn hx).symm }

theorem boundaryToEquator_comp_equatorToTwist :
    σ.boundaryToEquator hn ≫ σ.equatorToTwist hn =
      (σ.theorySpan hn).proj ≫ gammaTwistFunctor.map
        (P.plainNormalMap (range_erase_subset_equatorCoords n) (c := equatorNormal n)
          ((notMem_range_erase_iff hn _).2 rfl)).spectrumMap := by
  refine Action.Hom.ext ?_
  exact (σ.contraction (disjoint_range_auxiliary n) (last_mem_range hn)).spectrumMap_natural
    (σ.equatorContraction hn) (σ.boundaryEquatorMap hn) _ (Subtype.ext rfl)
    (fun _ => Subtype.ext rfl) fun _ => rfl

end Splitting

end StableSymmetryType

end StableHomotopy

end Canon

end
