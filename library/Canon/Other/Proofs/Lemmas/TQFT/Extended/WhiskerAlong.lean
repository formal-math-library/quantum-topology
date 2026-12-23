import Canon.Other.Proofs.Lemmas.TQFT.Extended.GlueAlong

/-!
# Horizontal composites with cylinders along relabellings

If two 2-bordisms are diffeomorphic along relabellings, then so are their horizontal composites
with the cylinders on two bordisms related by a relabelling which matches at the junction, on
either side.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Canon

open SignedSubmanifold

variable {ε : Type*} [InvolutiveNeg ε] {X X' Y Y' Z Z' : BordismPoints ε}
  {M N : MooreBordism X Y} {M' N' : MooreBordism X' Y'}

/-- A map of surfaces conjugated by the shear `(s, t, u) ↦ (s, t + ℓ s, u)`. -/
def shearConj (ℓ : ℝ → ℝ) (f : SurfaceAmbient → SurfaceAmbient) (q : SurfaceAmbient) :
    SurfaceAmbient :=
  ((f (q.1, (q.2.1 - ℓ q.1, q.2.2))).1,
    ((f (q.1, (q.2.1 - ℓ q.1, q.2.2))).2.1 + ℓ (f (q.1, (q.2.1 - ℓ q.1, q.2.2))).1,
      (f (q.1, (q.2.1 - ℓ q.1, q.2.2))).2.2))

/-- Signed maps conjugated by a shear are signed maps of the sheared surfaces. -/
theorem isSignedMap_shearConj {A A' : SignedSubmanifold ε 2 SurfaceAmbient}
    {f : SurfaceAmbient → SurfaceAmbient} (hf : IsSignedMap f A A') {ℓ : ℝ → ℝ}
    (hℓ : ContDiff ℝ ∞ ℓ) : IsSignedMap (shearConj ℓ f) (A.shear ℓ hℓ) (A'.shear ℓ hℓ) := by
  refine ((isSignedMap_map (Retractable.ofHomeomorph
      (planeProd BordismAmbient (timeShearPlane ℓ hℓ))
    (contDiff_planeProd (contDiff_timeShearPlane hℓ))
    (contDiff_planeProd_symm (contDiff_timeShearPlane_symm hℓ))) (subset_univ _)).comp
    (hf.comp (isSignedMap_map_inv (Retractable.ofHomeomorph
      (planeProd BordismAmbient (timeShearPlane ℓ hℓ))
      (contDiff_planeProd (contDiff_timeShearPlane hℓ))
      (contDiff_planeProd_symm (contDiff_timeShearPlane_symm hℓ))) (subset_univ _)))).congr
    fun q _ => ?_
  simp [shearConj, Retractable.ofHomeomorph, planeProd_symm, planeProd_apply, timeShearPlane]

/-- Conjugation by a shear keeps inverse maps inverse. -/
theorem leftInvOn_shearConj {A : SignedSubmanifold ε 2 SurfaceAmbient}
    {f g : SurfaceAmbient → SurfaceAmbient} (h : LeftInvOn g f A.carrier) {ℓ : ℝ → ℝ}
    (hℓ : ContDiff ℝ ∞ ℓ) :
    LeftInvOn (shearConj ℓ g) (shearConj ℓ f) (A.shear ℓ hℓ).carrier := fun q hq => by
  have e := h ((A.mem_shear hℓ q).1 hq)
  simp only [shearConj, add_sub_cancel_right, Prod.mk.eta, e, sub_add_cancel]

namespace TwoBordism

/-- Far out, the points of a 2-bordism lie over points of its ends. -/
theorem exists_mem_ends (S : TwoBordism M N) :
    ∃ R, 0 ≤ R ∧ M.length ≤ R ∧ N.length ≤ R ∧ ∀ q ∈ S.toSubmanifold.carrier,
      (q.1 < -R ∨ R < |q.2.1| → q.2 ∈ M.toSubmanifold.carrier) ∧
      (R < q.1 ∨ R < |q.2.1| → q.2 ∈ N.toSubmanifold.carrier) := by
  obtain ⟨δ, hδ, hl⟩ := S.exists_left
  obtain ⟨Rr, hr⟩ := S.exists_right
  obtain ⟨a, ha⟩ := S.exists_below
  obtain ⟨b, hb⟩ := S.exists_above
  set R := max (max (-a) b) (max (max Rr 0) (max M.length N.length))
  have hR : -a ≤ R ∧ b ≤ R ∧ Rr ≤ R ∧ 0 ≤ R ∧ M.length ≤ R ∧ N.length ≤ R := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [R]
  have hside : ∀ A : MooreBordism X Y, A.length ≤ R → ∀ q ∈ S.toSubmanifold.carrier,
      R < |q.2.1| → q.2 ∈ A.toSubmanifold.carrier := by
    intro A hA q hq h
    rcases lt_abs.1 h with h | h
    · exact (A.mem_iff_of_length_le (show A.length ≤ q.2.1 by linarith)).1.2
        ⟨trivial, ((hr q ⟨trivial, show Rr < q.2.1 by linarith, trivial⟩).1.1 hq).2.2⟩
    · exact (A.mem_iff_of_neg (show q.2.1 ≤ 0 by linarith)).1.2
        ⟨trivial, ((hl q ⟨trivial, show q.2.1 < δ by linarith, trivial⟩).1.1 hq).2.2⟩
  refine ⟨R, hR.2.2.2.1, hR.2.2.2.2.1, hR.2.2.2.2.2, fun q hq => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rcases h with h | h
    · exact ((ha q (show q.1 < a by linarith)).1.1 hq).2
    · exact hside M hR.2.2.2.2.1 q hq h
  · rcases h with h | h
    · exact ((hb q (show b < q.1 by linarith)).1.1 hq).2
    · exact hside N hR.2.2.2.2.2 q hq h

/-- The maps along relabellings which are exact outside a box, with the bounds used in gluing. -/
theorem IsDiffeomorphicAlong.exists_relabelled {φ : M.Relabelling M'} {ψ : N.Relabelling N'}
    {S : TwoBordism M N} {T : TwoBordism M' N'}
    (h : IsDiffeomorphicAlong φ.toDiffeo ψ.toDiffeo S T) :
    ∃ R f g, IsSignedMap f S.toSubmanifold T.toSubmanifold ∧
      IsSignedMap g T.toSubmanifold S.toSubmanifold ∧
      LeftInvOn g f S.toSubmanifold.carrier ∧ LeftInvOn f g T.toSubmanifold.carrier ∧
      0 ≤ R ∧ M.length ≤ R ∧ N.length ≤ R ∧
      (∀ q ∈ S.toSubmanifold.carrier,
        (q.1 < -R ∨ R < |q.2.1| → q.2 ∈ M.toSubmanifold.carrier ∧ f q = Prod.map id φ.toFun q) ∧
        (R < q.1 ∨ R < |q.2.1| → q.2 ∈ N.toSubmanifold.carrier ∧ f q = Prod.map id ψ.toFun q)) ∧
      ∀ q ∈ T.toSubmanifold.carrier,
        (q.1 < -R ∨ R < |q.2.1| → q.2 ∈ M'.toSubmanifold.carrier ∧ g q = Prod.map id φ.invFun q) ∧
        (R < q.1 ∨ R < |q.2.1| → q.2 ∈ N'.toSubmanifold.carrier ∧ g q = Prod.map id
            ψ.invFun q) := by
  obtain ⟨R₀, f, g, hf, hg, hgf, hfg, e₁, e₂⟩ := h.exists_exact (R₁ := 0)
    (fun p hp _ => φ.fst_toFun p hp) fun p hp _ => ψ.fst_toFun p hp
  obtain ⟨R₁, hR₁, e₃, e₄⟩ := exists_exact_inverse (T := T) (α := φ) (β := ψ) hgf e₁ e₂
  obtain ⟨RS, hS0, hSM, hSN, hS⟩ := S.exists_mem_ends
  obtain ⟨RT, -, -, -, hT⟩ := T.exists_mem_ends
  set R := max R₁ (max RS RT)
  have hR : R₁ ≤ R ∧ RS ≤ R ∧ RT ≤ R := ⟨le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨R, f, g, hf, hg, hgf, hfg, hS0.trans hR.2.1, hSM.trans hR.2.1, hSN.trans hR.2.1,
    fun q hq => ⟨fun h => ⟨(hS q hq).1 (h.imp (by intro h; linarith) (by intro h; linarith)),
        e₁ ⟨hq, h.imp (by intro h; linarith) (by intro h; linarith)⟩⟩,
      fun h => ⟨(hS q hq).2 (h.imp (by intro h; linarith) (by intro h; linarith)),
        e₂ ⟨hq, h.imp (by intro h; linarith) (by intro h; linarith)⟩⟩⟩,
    fun q hq => ⟨fun h => ⟨(hT q hq).1 (h.imp (by intro h; linarith) (by intro h; linarith)),
        e₃ ⟨hq, h.imp (by intro h; linarith) (by intro h; linarith)⟩⟩,
      fun h => ⟨(hT q hq).2 (h.imp (by intro h; linarith) (by intro h; linarith)),
        e₄ ⟨hq, h.imp (by intro h; linarith) (by intro h; linarith)⟩⟩⟩⟩

/-- Composites on the right with cylinders are diffeomorphic along concatenated relabellings. -/
theorem exists_whiskerRight {P : MooreBordism Y Z} {P' : MooreBordism Y' Z'}
    {φ : M.Relabelling M'} {ψ : N.Relabelling N'} (χ : P.Relabelling P') {S : TwoBordism M N}
    {T : TwoBordism M' N'} (h : IsDiffeomorphicAlong φ.toDiffeo ψ.toDiffeo S T)
    (j : EqOn φ.target.toFun χ.source.toFun Y.toSubmanifold.carrier)
    (j' : EqOn ψ.target.toFun χ.source.toFun Y.toSubmanifold.carrier) :
    ∃ U U', IsHorizComp S (TwoBordism.id P) U ∧ IsHorizComp T (TwoBordism.id P') U' ∧
      IsDiffeomorphicAlong (φ.hcomp χ j).toDiffeo (ψ.hcomp χ j').toDiffeo U U' := by
  obtain ⟨R, f, f', hf, hf', hff, hff', hR0, hRM, hRN, ef, ef'⟩ := h.exists_relabelled
  obtain ⟨η₁, B₁, D₁, hη₁, hη₁1, hB₁, hM₁, hN₁, hp₁⟩ := S.exists_adapted_bound
  obtain ⟨η₂, B₂, D₂, hη₂, -, -, -, -, hp₂⟩ := T.exists_adapted_bound
  obtain ⟨δP, hδP, hPs⟩ := (TwoBordism.id P).exists_leftOfCurve_shear
  obtain ⟨δP', hδP', hPs'⟩ := (TwoBordism.id P').exists_leftOfCurve_shear
  obtain ⟨dφ, hdφ, hφ⟩ := φ.exists_collar
  obtain ⟨dψ, hdψ, hψ⟩ := ψ.exists_collar
  obtain ⟨dχ, hdχ, hχ⟩ := χ.exists_collar
  set η := min (min (min η₁ η₂) (min δP δP')) (min dφ (min dψ dχ))
  have hη : η ≤ η₁ ∧ η ≤ η₂ ∧ η ≤ δP ∧ η ≤ δP' ∧ η ≤ dφ ∧ η ≤ dψ ∧ η ≤ dχ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [η]
  have hη0 : 0 < η := lt_min (lt_min (lt_min hη₁ hη₂) (lt_min hδP hδP'))
    (lt_min hdφ (lt_min hdψ hdχ))
  set B := max (max B₁ B₂) R
  set D := max (max D₁ D₂) (R + 2)
  have hBD : B₁ ≤ B ∧ B₂ ≤ B ∧ R ≤ B ∧ D₁ ≤ D ∧ D₂ ≤ D ∧ R + 2 ≤ D :=
    ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      le_max_right _ _, (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩
  obtain ⟨k, hk, hkm, hkL, hkR⟩ := exists_plateau_profile (M := M) (M' := N)
    (hB₁.trans hBD.1) (hM₁.trans hBD.2.2.2.1) (hN₁.trans hBD.2.2.2.1)
  have hk' : IsProfile M' N' k := by
    obtain ⟨K, hl, hr⟩ := hk.eventually_eq
    exact ⟨hk.contDiff, hk.nonneg, K, fun s hs => (hl s hs).trans φ.length_eq,
      fun s hs => (hr s hs).trans ψ.length_eq⟩
  have hS := (hp₁ B hBD.1 k (fun s hs => hBD.2.2.2.1.trans (hkm s hs).ge) hkL hkR).mono
    (U' := rightOfCurve fun s => k s - η)
    fun q (hq : k q.1 - η < q.2.1) => show k q.1 - η₁ < q.2.1 by linarith
  have hT := (hp₂ B hBD.2.1 k (fun s hs => hBD.2.2.2.2.1.trans (hkm s hs).ge)
    (fun s hs => φ.length_eq ▸ hkL s hs) (fun s hs => ψ.length_eq ▸ hkR s hs)).mono
    (U' := rightOfCurve fun s => k s - η)
    fun q (hq : k q.1 - η < q.2.1) => show k q.1 - η₂ < q.2.1 by linarith
  have hP := (hPs k hk.contDiff).mono (U' := leftOfCurve fun s => k s + η)
    fun q (hq : q.2.1 < k q.1 + η) => show q.2.1 < k q.1 + δP by linarith
  have hP' := (hPs' k hk.contDiff).mono (U' := leftOfCurve fun s => k s + η)
    fun q (hq : q.2.1 < k q.1 + η) => show q.2.1 < k q.1 + δP' by linarith
  obtain ⟨U, hU₁, hU₂⟩ := exists_glue_profile S (TwoBordism.id P) hk hη0 hS hP
  obtain ⟨U', hU₁', hU₂'⟩ := exists_glue_profile T (TwoBordism.id P') hk' hη0 hT hP'
  refine ⟨U, U', ⟨k, hk, η, hη0, hS, hP, hU₁, hU₂⟩, ⟨k, hk', η, hη0, hT, hP', hU₁', hU₂'⟩, ?_⟩
  obtain ⟨Dk, hDk⟩ := hk.exists_bound
  obtain ⟨K, hKl, hKr⟩ := hk.eventually_eq
  have hregion : ∀ q : SurfaceAmbient, k q.1 - η < q.2.1 →
      (q.1 < -B ∧ q.1 < -R ∧ M.length - dφ < q.2.1) ∨
      (B < q.1 ∧ R < q.1 ∧ N.length - dψ < q.2.1) ∨ R < q.2.1 := by
    intro q hq
    rcases lt_or_ge q.1 (-B) with h | h
    · exact Or.inl ⟨h, by linarith, by linarith [hkL q.1 h.le]⟩
    rcases lt_or_ge B q.1 with h' | h'
    · exact Or.inr (Or.inl ⟨h', by linarith, by linarith [hkR q.1 h'.le]⟩)
    · exact Or.inr (Or.inr (by linarith [hkm q.1 ⟨h, h'⟩]))
  have hgmem : ∀ q ∈ ((TwoBordism.id P).toSubmanifold.shear k hk.contDiff).carrier,
      (q.2.1 - k q.1, q.2.2) ∈ P.toSubmanifold.carrier := fun q hq =>
    ((SignedSubmanifold.mem_shear _ hk.contDiff q).1 hq).2
  refine isDiffeomorphicAlong_of_pieces hk.contDiff.continuous hη0 hU₁ hU₂ hU₁' hU₂' hf hf'
    (isSignedMap_shearConj χ.isSignedMap_toFun.cylinder hk.contDiff)
    (isSignedMap_shearConj χ.isSignedMap_invFun.cylinder hk.contDiff) hff hff'
    (leftInvOn_shearConj (A := P.toSubmanifold.cylinder)
      (fun p hp => Prod.ext rfl (χ.left_inv hp.2)) hk.contDiff)
    (leftInvOn_shearConj (A := P'.toSubmanifold.cylinder)
      (fun p hp => Prod.ext rfl (χ.right_inv hp.2)) hk.contDiff)
    (fun q hq hqk => ?_) (fun q hq hqk => ?_) (fun q hq _ => ?_) (fun q hq _ => ?_)
    (fun q hq h₁ h₂ => ?_) (R := max (max B |K|) (Dk + P.length + R)) (fun q hq hqR => ?_)
    fun q hq hqR => ?_
  · rcases hregion q hqk with ⟨-, h, -⟩ | ⟨-, h, -⟩ | h
    · obtain ⟨hm, e⟩ := (ef q hq).1 (Or.inl h)
      exact ⟨by rw [e]; rfl, by rw [e]; exact φ.fst_toFun _ hm⟩
    · obtain ⟨hm, e⟩ := (ef q hq).2 (Or.inl h)
      exact ⟨by rw [e]; rfl, by rw [e]; exact ψ.fst_toFun _ hm⟩
    · obtain ⟨hm, e⟩ := (ef q hq).1 (Or.inr (lt_abs.2 (Or.inl h)))
      exact ⟨by rw [e]; rfl, by rw [e]; exact φ.fst_toFun _ hm⟩
  · rcases hregion q hqk with ⟨-, h, -⟩ | ⟨-, h, -⟩ | h
    · obtain ⟨hm, e⟩ := (ef' q hq).1 (Or.inl h)
      exact ⟨by rw [e]; rfl, by rw [e]; exact φ.fst_invFun hm⟩
    · obtain ⟨hm, e⟩ := (ef' q hq).2 (Or.inl h)
      exact ⟨by rw [e]; rfl, by rw [e]; exact ψ.fst_invFun hm⟩
    · obtain ⟨hm, e⟩ := (ef' q hq).1 (Or.inr (lt_abs.2 (Or.inl h)))
      exact ⟨by rw [e]; rfl, by rw [e]; exact φ.fst_invFun hm⟩
  · have hm := hgmem q hq
    exact ⟨rfl, by simp [shearConj, χ.fst_toFun _ hm]⟩
  · have hm : (q.2.1 - k q.1, q.2.2) ∈ P'.toSubmanifold.carrier :=
      ((SignedSubmanifold.mem_shear _ hk.contDiff q).1 hq).2
    exact ⟨rfl, by simp [shearConj, χ.fst_invFun hm]⟩
  · have hqS := (hU₁ q h₂).1.1 hq
    have hv := ((hS q h₁).1.1 hqS).2.2
    have hg : shearConj k (Prod.map id χ.toFun) q = (q.1, (q.2.1, χ.source.toFun q.2.2)) := by
      have e := (hχ _ (hgmem q ((hU₂ q h₁).1.1 hq))).1 (show q.2.1 - k q.1 < dχ by linarith)
      simp [shearConj, e]
    rw [hg, ← j hv]
    rcases hregion q h₁ with ⟨-, h, ht⟩ | ⟨-, h, ht⟩ | h
    · obtain ⟨hm, e⟩ := (ef q hqS).1 (Or.inl h)
      rw [e]
      exact Prod.ext rfl ((hφ _ hm).2 ht)
    · obtain ⟨hm, e⟩ := (ef q hqS).2 (Or.inl h)
      rw [e, j hv, ← j' hv]
      exact Prod.ext rfl ((hψ _ hm).2 ht)
    · obtain ⟨hm, e⟩ := (ef q hqS).1 (Or.inr (lt_abs.2 (Or.inl h)))
      rw [e]
      exact Prod.ext rfl ((hφ _ hm).2 (by linarith))
  all_goals
    have hb := le_max_left (max B |K|) (Dk + P.length + R)
    have hb' := le_max_right (max B |K|) (Dk + P.length + R)
    have hPl := P.length_nonneg
    have hK := (le_abs_self K).trans ((le_max_right B |K|).trans hb)
    have hB' := (le_max_left B |K|).trans hb
    have hDk0 := (hk.nonneg q.1).trans (hDk q.1)
    refine ⟨fun hle => ?_, fun hlt => ?_⟩
  · have hqS := (hU₁ q (show q.2.1 < k q.1 + η by linarith)).1.1 hq
    obtain ⟨-, e⟩ := (ef q hqS).1 (hqR.imp (fun h => by linarith) fun h => by linarith)
    rw [e]
    refine Prod.ext rfl ?_
    show φ.toFun q.2 = MooreBordism.Relabelling.hcompFun M.length φ.toFun χ.toFun q.2
    rw [MooreBordism.Relabelling.hcompFun, if_pos]
    rcases hqR with h | h
    · exact hle.trans (hKl q.1 (by linarith)).le
    · rcases lt_abs.1 h with h | h
      · linarith [hDk q.1]
      · linarith [M.length_nonneg]
  · have hm := hgmem q ((hU₂ q (show k q.1 - η < q.2.1 by linarith)).1.1 hq)
    rcases hqR with h | h
    · have hkq := hKl q.1 (by linarith)
      refine Prod.ext rfl ?_
      show _ = MooreBordism.Relabelling.hcompFun M.length φ.toFun χ.toFun q.2
      rw [MooreBordism.Relabelling.hcompFun, if_neg (by linarith),
        show q.2 - (M.length, 0) = (q.2.1 - k q.1, q.2.2) by rw [hkq]; simp [Prod.ext_iff]]
      simp [shearConj, hkq, Prod.ext_iff]
    · have hh : Dk + P.length + R < q.2.1 := by
        rcases lt_abs.1 h with h | h
        · linarith
        · linarith [hk.nonneg q.1]
      have e₁ := χ.toFun_of_length_le hm (show P.length ≤ q.2.1 - k q.1 by linarith [hDk q.1])
      have hmem : q.2 ∈ (M.comp P).toSubmanifold.carrier :=
        ((M.comp P).mem_iff_of_length_le (show M.length + P.length ≤ q.2.1 by
          linarith [hKl (-|K|) (by linarith [le_abs_self K]), hDk (-|K|)])).1.2 ⟨trivial,
            ((P.mem_iff_of_length_le (show P.length ≤ q.2.1 - k q.1 by
              linarith [hDk q.1])).1.1 hm).2⟩
      rw [Prod.map, (φ.hcomp χ j).toFun_of_length_le hmem (show M.length + P.length ≤ q.2.1 by
        linarith [hKl (-|K|) (by linarith [le_abs_self K]), hDk (-|K|)])]
      simp [shearConj, e₁]
  · have hqS := (hU₁ q (show q.2.1 < k q.1 + η by linarith)).1.1 hq
    obtain ⟨-, e⟩ := (ef q hqS).2 (hqR.imp (fun h => by linarith) fun h => by linarith)
    rw [e]
    refine Prod.ext rfl ?_
    show ψ.toFun q.2 = MooreBordism.Relabelling.hcompFun N.length ψ.toFun χ.toFun q.2
    rw [MooreBordism.Relabelling.hcompFun, if_pos]
    rcases hqR with h | h
    · exact hle.trans (hKr q.1 (by linarith)).le
    · rcases lt_abs.1 h with h | h
      · linarith [hDk q.1]
      · linarith [N.length_nonneg]
  · have hm := hgmem q ((hU₂ q (show k q.1 - η < q.2.1 by linarith)).1.1 hq)
    rcases hqR with h | h
    · have hkq := hKr q.1 (by linarith)
      refine Prod.ext rfl ?_
      show _ = MooreBordism.Relabelling.hcompFun N.length ψ.toFun χ.toFun q.2
      rw [MooreBordism.Relabelling.hcompFun, if_neg (by linarith),
        show q.2 - (N.length, 0) = (q.2.1 - k q.1, q.2.2) by rw [hkq]; simp [Prod.ext_iff]]
      simp [shearConj, hkq, Prod.ext_iff]
    · have hh : Dk + P.length + R < q.2.1 := by
        rcases lt_abs.1 h with h | h
        · linarith
        · linarith [hk.nonneg q.1]
      have e₁ := χ.toFun_of_length_le hm (show P.length ≤ q.2.1 - k q.1 by linarith [hDk q.1])
      have hmem : q.2 ∈ (N.comp P).toSubmanifold.carrier :=
        ((N.comp P).mem_iff_of_length_le (show N.length + P.length ≤ q.2.1 by
          linarith [hKr |K| (le_abs_self K), hDk |K|])).1.2 ⟨trivial,
            ((P.mem_iff_of_length_le (show P.length ≤ q.2.1 - k q.1 by
              linarith [hDk q.1])).1.1 hm).2⟩
      rw [Prod.map, (ψ.hcomp χ j').toFun_of_length_le hmem (show N.length + P.length ≤ q.2.1 by
        linarith [hKr |K| (le_abs_self K), hDk |K|])]
      simp [shearConj, e₁]

/-- Composites on the left with cylinders are diffeomorphic along concatenated relabellings. -/
theorem exists_whiskerLeft {A B : MooreBordism Y Z} {A' B' : MooreBordism Y' Z'}
    {P : MooreBordism X Y} {P' : MooreBordism X' Y'} (χ : P.Relabelling P')
    {φ : A.Relabelling A'} {ψ : B.Relabelling B'} {S : TwoBordism A B} {T : TwoBordism A' B'}
    (h : IsDiffeomorphicAlong φ.toDiffeo ψ.toDiffeo S T)
    (j : EqOn χ.target.toFun φ.source.toFun Y.toSubmanifold.carrier)
    (j' : EqOn χ.target.toFun ψ.source.toFun Y.toSubmanifold.carrier) :
    ∃ U U', IsHorizComp (TwoBordism.id P) S U ∧ IsHorizComp (TwoBordism.id P') T U' ∧
      IsDiffeomorphicAlong (χ.hcomp φ j).toDiffeo (χ.hcomp ψ j').toDiffeo U U' := by
  obtain ⟨R, f, f', hf, hf', hff, hff', hR0, hRA, hRB, ef, ef'⟩ := h.exists_relabelled
  obtain ⟨δS, hδS, hSs⟩ := S.exists_leftOfCurve_shear
  obtain ⟨δT, hδT, hTs⟩ := T.exists_leftOfCurve_shear
  obtain ⟨δ₁, hδ₁, -, hPr⟩ := P.exists_collar
  obtain ⟨δ₂, hδ₂, -, hPr'⟩ := P'.exists_collar
  obtain ⟨dφ, hdφ, hφ⟩ := φ.exists_collar
  obtain ⟨dψ, hdψ, hψ⟩ := ψ.exists_collar
  obtain ⟨dχ, hdχ, hχ⟩ := χ.exists_collar
  set η := min (min (min δS δT) (min δ₁ δ₂)) (min (min dφ dψ) (min dχ 1))
  have hη : η ≤ δS ∧ η ≤ δT ∧ η ≤ δ₁ ∧ η ≤ δ₂ ∧ η ≤ dφ ∧ η ≤ dψ ∧ η ≤ dχ ∧ η ≤ 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [η]
  have hη0 : 0 < η := lt_min (lt_min (lt_min hδS hδT) (lt_min hδ₁ hδ₂))
    (lt_min (lt_min hdφ hdψ) (lt_min hdχ one_pos))
  set L := P.length
  have hL' : P'.length = L := χ.length_eq.symm
  have hD : L ≤ L + R + 2 := by linarith
  obtain ⟨k, hk, hkm, hkL, hkR⟩ := exists_plateau_profile (M := P) (M' := P) hR0 hD hD
  have hk' : IsProfile P' P' k := by
    obtain ⟨K, hl, hr⟩ := hk.eventually_eq
    exact ⟨hk.contDiff, hk.nonneg, K, fun s hs => (hl s hs).trans hL'.symm,
      fun s hs => (hr s hs).trans hL'.symm⟩
  have hkle : ∀ s, L ≤ k s := by
    intro s
    rcases lt_or_ge s (-R) with h | h
    · exact hkL s h.le
    rcases lt_or_ge R s with h' | h'
    · exact hkR s h'.le
    · exact (hkm s ⟨h, h'⟩).symm ▸ hD
  -- below the heights of the box the profile is low, inside it is beyond the box
  have hregion : ∀ q : SurfaceAmbient, q.2.1 < L + η →
      q.1 < -R ∨ R < q.1 ∨ q.2.1 - k q.1 < -R := by
    intro q hq
    rcases lt_or_ge q.1 (-R) with h | h
    · exact Or.inl h
    rcases lt_or_ge R q.1 with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (by rw [hkm q.1 ⟨h, h'⟩]; linarith))
  have hS := (hPr.cylinder (isOpen_Ioi.prod isOpen_univ)).mono
    (U' := rightOfCurve fun s => k s - η) fun q (hq : k q.1 - η < q.2.1) =>
      ⟨trivial, show L - δ₁ < q.2.1 by linarith [hkle q.1], trivial⟩
  have hS' := (hPr'.cylinder (isOpen_Ioi.prod isOpen_univ)).mono
    (U' := rightOfCurve fun s => k s - η) fun q (hq : k q.1 - η < q.2.1) =>
      ⟨trivial, show P'.length - δ₂ < q.2.1 by linarith [hkle q.1], trivial⟩
  have hT := (hSs k hk.contDiff).mono (U' := leftOfCurve fun s => k s + η)
    fun q (hq : q.2.1 < k q.1 + η) => show q.2.1 < k q.1 + δS by linarith
  have hT' := (hTs k hk.contDiff).mono (U' := leftOfCurve fun s => k s + η)
    fun q (hq : q.2.1 < k q.1 + η) => show q.2.1 < k q.1 + δT by linarith
  obtain ⟨U, hU₁, hU₂⟩ := exists_glue_profile (TwoBordism.id P) S hk hη0 hS hT
  obtain ⟨U', hU₁', hU₂'⟩ := exists_glue_profile (TwoBordism.id P') T hk' hη0 hS' hT'
  refine ⟨U, U', ⟨k, hk, η, hη0, hS, hT, hU₁, hU₂⟩, ⟨k, hk', η, hη0, hS', hT', hU₁', hU₂'⟩, ?_⟩
  -- moved to the time `L`, the curve still separates the two pieces
  have hright : ∀ {W C S' : SignedSubmanifold ε 2 SurfaceAmbient} {d : ℝ} {Q : BordismPoints ε},
      η ≤ d → AgreeOn (leftOfCurve fun s => k s + η) W C →
      AgreeOn (rightOfCurve fun s => k s - η) W S' →
      AgreeOn {q | L - d < q.2.1} C Q.sheet → AgreeOn (leftOfCurve fun s => k s + η) S' Q.sheet →
      AgreeOn (rightOfCurve fun _ => L - η) W S' := by
    intro W C S' d Q hd h₁ h₂ hC hS' q hq
    rcases lt_or_ge (k q.1 - η) q.2.1 with h | h
    · exact h₂ q h
    · have hl : q ∈ leftOfCurve fun s => k s + η := show q.2.1 < k q.1 + η by linarith
      exact (((h₁.mono inter_subset_left).trans (hC.mono inter_subset_right)).trans
        (hS'.mono inter_subset_left).symm) q
        ⟨hl, show L - d < q.2.1 by linarith [show L - η < q.2.1 from hq]⟩
  have hU₁c : AgreeOn (leftOfCurve fun _ => L + η) U.toSubmanifold
      (TwoBordism.id P).toSubmanifold :=
    hU₁.mono fun q (hq : q.2.1 < L + η) => show q.2.1 < k q.1 + η by linarith [hkle q.1]
  have hU₁c' : AgreeOn (leftOfCurve fun _ => L + η) U'.toSubmanifold
      (TwoBordism.id P').toSubmanifold :=
    hU₁'.mono fun q (hq : q.2.1 < L + η) => show q.2.1 < k q.1 + η by linarith [hkle q.1]
  have hU₂c := hright hη.2.2.1 hU₁ hU₂ ((hPr.cylinder (isOpen_Ioi.prod isOpen_univ)).mono
    fun q (hq : L - δ₁ < q.2.1) => ⟨trivial, hq, trivial⟩) hT
  have hU₂c' := hright hη.2.2.2.1 hU₁' hU₂' ((hPr'.cylinder (isOpen_Ioi.prod isOpen_univ)).mono
    fun q (hq : L - δ₂ < q.2.1) =>
      ⟨trivial, show P'.length - δ₂ < q.2.1 by rwa [hL'], trivial⟩) hT'
  obtain ⟨Dk, hDk⟩ := hk.exists_bound
  obtain ⟨K, hKl, hKr⟩ := hk.eventually_eq
  have hshear : ∀ q ∈ (S.toSubmanifold.shear k hk.contDiff).carrier,
      (q.1, (q.2.1 - k q.1, q.2.2)) ∈ S.toSubmanifold.carrier :=
    fun q hq => (S.toSubmanifold.mem_shear hk.contDiff q).1 hq
  refine isDiffeomorphicAlong_of_pieces continuous_const hη0 hU₁c hU₂c hU₁c' hU₂c'
    χ.isSignedMap_toFun.cylinder χ.isSignedMap_invFun.cylinder
    (isSignedMap_shearConj hf hk.contDiff) (isSignedMap_shearConj hf' hk.contDiff)
    (fun p hp => Prod.ext rfl (χ.left_inv hp.2)) (fun p hp => Prod.ext rfl (χ.right_inv hp.2))
    (leftInvOn_shearConj hff hk.contDiff) (leftInvOn_shearConj hff' hk.contDiff)
    (fun q hq _ => ⟨rfl, χ.fst_toFun _ hq.2⟩) (fun q hq _ => ⟨rfl, χ.fst_invFun hq.2⟩)
    (fun q hq hqk => ?_) (fun q hq hqk => ?_) (fun q hq h₁ h₂ => ?_)
    (R := max (max R |K|) (Dk + A.length + B.length + R)) (fun q hq hqR => ?_) fun q hq hqR => ?_
  · have hm := hshear q hq
    rcases hregion q hqk with h | h | h
    · obtain ⟨hm', e⟩ := (ef _ hm).1 (Or.inl h)
      simp [shearConj, e, φ.fst_toFun _ hm']
    · obtain ⟨hm', e⟩ := (ef _ hm).2 (Or.inl h)
      simp [shearConj, e, ψ.fst_toFun _ hm']
    · obtain ⟨hm', e⟩ := (ef _ hm).1 (Or.inr (lt_abs.2 (Or.inr (show R < -(q.2.1 - k q.1) by
          linarith))))
      simp [shearConj, e, φ.fst_toFun _ hm']
  · have hm := (T.toSubmanifold.mem_shear hk.contDiff q).1 hq
    rcases hregion q hqk with h | h | h
    · obtain ⟨hm', e⟩ := (ef' _ hm).1 (Or.inl h)
      simp [shearConj, e, φ.fst_invFun hm']
    · obtain ⟨hm', e⟩ := (ef' _ hm).2 (Or.inl h)
      simp [shearConj, e, ψ.fst_invFun hm']
    · obtain ⟨hm', e⟩ := (ef' _ hm).1 (Or.inr (lt_abs.2 (Or.inr (show R < -(q.2.1 - k q.1) by
          linarith))))
      simp [shearConj, e, φ.fst_invFun hm']
  · have hqP := (hU₁c q h₂).1.1 hq
    have hm := hshear q ((hU₂c q h₁).1.1 hq)
    have hv : q.2.2 ∈ Y.toSubmanifold.carrier :=
      ((hPr.cylinder (isOpen_Ioi.prod isOpen_univ) q
        ⟨trivial, show L - δ₁ < q.2.1 by linarith, trivial⟩).1.1 hqP).2.2
    have ef₁ : Prod.map id χ.toFun q = (q.1, (q.2.1, χ.target.toFun q.2.2)) :=
      Prod.ext rfl ((hχ _ hqP.2).2 (show L - dχ < q.2.1 by linarith))
    rw [ef₁]
    have htk : q.2.1 - k q.1 < η := by linarith [hkle q.1]
    rcases hregion q h₂ with h | h | h
    · obtain ⟨hm', e⟩ := (ef _ hm).1 (Or.inl h)
      simp [shearConj, e, (hφ _ hm').1 (show q.2.1 - k q.1 < dφ by linarith), j hv]
    · obtain ⟨hm', e⟩ := (ef _ hm).2 (Or.inl h)
      simp [shearConj, e, (hψ _ hm').1 (show q.2.1 - k q.1 < dψ by linarith), j' hv]
    · obtain ⟨hm', e⟩ := (ef _ hm).1 (Or.inr (lt_abs.2 (Or.inr (show R < -(q.2.1 - k q.1) by
          linarith))))
      simp [shearConj, e, (hφ _ hm').1 (show q.2.1 - k q.1 < dφ by linarith), j hv]
  all_goals
    have hb := le_max_left (max R |K|) (Dk + A.length + B.length + R)
    have hb' := le_max_right (max R |K|) (Dk + A.length + B.length + R)
    have hK := (le_abs_self K).trans ((le_max_right R |K|).trans hb)
    have hRR := (le_max_left R |K|).trans hb
    have hAl := A.length_nonneg
    have hBl := B.length_nonneg
    have hDkq := hDk q.1
    have hLk := hkle q.1
    have hL0 : 0 ≤ L := P.length_nonneg
    refine ⟨fun hle => ?_, fun hlt => ?_⟩
  · exact Prod.ext rfl (if_pos hle).symm
  on_goal 2 => exact Prod.ext rfl (if_pos hle).symm
  all_goals have hm := hshear q ((hU₂c q (show L - η < q.2.1 by linarith)).1.1 hq)
  · rcases hqR with h | h
    · have hkq : k q.1 = L := hKl q.1 (by linarith)
      obtain ⟨-, e⟩ := (ef _ hm).1 (Or.inl (show q.1 < -R by linarith))
      rw [show shearConj k f q = (q.1, ((φ.toFun (q.2.1 - k q.1, q.2.2)).1 + k q.1,
        (φ.toFun (q.2.1 - k q.1, q.2.2)).2)) by simp [shearConj, e]]
      refine Prod.ext rfl ?_
      show _ = MooreBordism.Relabelling.hcompFun P.length χ.toFun φ.toFun q.2
      rw [MooreBordism.Relabelling.hcompFun, if_neg (not_le.2 hlt),
        show q.2 - (P.length, 0) = (q.2.1 - k q.1, q.2.2) by rw [hkq]; simp [Prod.ext_iff, L]]
      simp [hkq, Prod.ext_iff, L]
    · have hh : Dk + A.length + B.length + R < q.2.1 := by
        rcases lt_abs.1 h with h | h
        · linarith
        · linarith [hk.nonneg q.1]
      obtain ⟨hm', e⟩ := (ef _ hm).1 (Or.inr (lt_abs.2 (Or.inl (show R < q.2.1 - k q.1 by
        linarith))))
      have hv := ((A.mem_iff_of_length_le (show A.length ≤ q.2.1 - k q.1 by linarith)).1.1 hm').2
      have hmem : q.2 ∈ (P.comp A).toSubmanifold.carrier :=
        ((P.comp A).mem_iff_of_length_le (show L + A.length ≤ q.2.1 by linarith)).1.2 ⟨trivial, hv⟩
      rw [Prod.map, (χ.hcomp φ j).toFun_of_length_le hmem (show L + A.length ≤ q.2.1 by linarith)]
      simp [shearConj, e, φ.toFun_of_length_le hm' (show A.length ≤ q.2.1 - k q.1 by linarith)]
  · rcases hqR with h | h
    · have hkq : k q.1 = L := hKr q.1 (by linarith)
      obtain ⟨-, e⟩ := (ef _ hm).2 (Or.inl (show R < q.1 by linarith))
      rw [show shearConj k f q = (q.1, ((ψ.toFun (q.2.1 - k q.1, q.2.2)).1 + k q.1,
        (ψ.toFun (q.2.1 - k q.1, q.2.2)).2)) by simp [shearConj, e]]
      refine Prod.ext rfl ?_
      show _ = MooreBordism.Relabelling.hcompFun P.length χ.toFun ψ.toFun q.2
      rw [MooreBordism.Relabelling.hcompFun, if_neg (not_le.2 hlt),
        show q.2 - (P.length, 0) = (q.2.1 - k q.1, q.2.2) by rw [hkq]; simp [Prod.ext_iff, L]]
      simp [hkq, Prod.ext_iff, L]
    · have hh : Dk + A.length + B.length + R < q.2.1 := by
        rcases lt_abs.1 h with h | h
        · linarith
        · linarith [hk.nonneg q.1]
      obtain ⟨hm', e⟩ := (ef _ hm).2 (Or.inr (lt_abs.2 (Or.inl (show R < q.2.1 - k q.1 by
        linarith))))
      have hv := ((B.mem_iff_of_length_le (show B.length ≤ q.2.1 - k q.1 by linarith)).1.1 hm').2
      have hmem : q.2 ∈ (P.comp B).toSubmanifold.carrier :=
        ((P.comp B).mem_iff_of_length_le (show L + B.length ≤ q.2.1 by linarith)).1.2 ⟨trivial, hv⟩
      rw [Prod.map, (χ.hcomp ψ j').toFun_of_length_le hmem (show L + B.length ≤ q.2.1 by linarith)]
      simp [shearConj, e, ψ.toFun_of_length_le hm' (show B.length ≤ q.2.1 - k q.1 by linarith)]

end TwoBordism

end Canon
