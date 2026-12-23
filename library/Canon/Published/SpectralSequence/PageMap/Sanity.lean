import Canon.Published.SpectralSequence.PageMap
import Canon.Lemmas.Homology.StepFiltration
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The induced maps of spectral sequences: functoriality, differentials, and an example
-/

namespace Published.SpectralSequence.Sanity

open FilteredComplex

universe u v

section General

variable {R : Type u} [Ring R] {A B C D A' B' C' D' : Type v}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  [AddCommGroup D] [Module R D]
  [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B'] [AddCommGroup C'] [Module R C']
  [AddCommGroup D'] [Module R D']
  {dIn : A →ₗ[R] B} {dOut : B →ₗ[R] C} {dNext : C →ₗ[R] D}
  {dIn' : A' →ₗ[R] B'} {dOut' : B' →ₗ[R] C'} {dNext' : C' →ₗ[R] D'}
  {FA : ℤ → Submodule R A} {FB : ℤ → Submodule R B} {FC : ℤ → Submodule R C}
  {FD : ℤ → Submodule R D}
  {FA' : ℤ → Submodule R A'} {FB' : ℤ → Submodule R B'} {FC' : ℤ → Submodule R C'}
  {FD' : ℤ → Submodule R D'}
  {fA : A →ₗ[R] A'} {fB : B →ₗ[R] B'} {fC : C →ₗ[R] C'} {fD : D →ₗ[R] D'}

/-- The induced map sends the class of `z` to the class of `f z`: an element of `Z'_r^p` equal to
`f z` has the class that is the value at the class of `z`. -/
theorem pageMap_mk_eq_mk (hIn : fB ∘ₗ dIn = dIn' ∘ₗ fA) (hOut : fC ∘ₗ dOut = dOut' ∘ₗ fB)
    (hA : ∀ p, FA p ≤ (FA' p).comap fA) (hB : ∀ p, FB p ≤ (FB' p).comap fB)
    (hC : ∀ p, FC p ≤ (FC' p).comap fC) (r p : ℤ) (z : cycles dOut FB FC r p)
    (z' : cycles dOut' FB' FC' r p) (h : fB z = z') :
    pageMap hIn hOut hA hB hC r p (Submodule.Quotient.mk z) = Submodule.Quotient.mk z' :=
  congrArg Submodule.Quotient.mk (Subtype.ext h)

/-- The identity map induces the identity map. -/
theorem pageMap_id (r p : ℤ) :
    pageMap (dIn := dIn) (dOut := dOut) (FA := FA) (FB := FB) (FC := FC) (fA := LinearMap.id)
      (fB := LinearMap.id) (fC := LinearMap.id) rfl rfl (fun _ => le_rfl) (fun _ => le_rfl)
      (fun _ => le_rfl) r p = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact pageMap_mk_eq_mk _ _ _ _ _ _ _ z z rfl

/-- The induced maps are maps of complexes: they commute with the differentials
`d_r : E_r^p → E_r^(p+r)`. -/
theorem pageDifferential_pageMap (h₁ : dOut ∘ₗ dIn = 0) (h₂ : dNext ∘ₗ dOut = 0)
    (h₁' : dOut' ∘ₗ dIn' = 0) (h₂' : dNext' ∘ₗ dOut' = 0)
    (hIn : fB ∘ₗ dIn = dIn' ∘ₗ fA) (hOut : fC ∘ₗ dOut = dOut' ∘ₗ fB)
    (hNext : fD ∘ₗ dNext = dNext' ∘ₗ fC)
    (hA : ∀ p, FA p ≤ (FA' p).comap fA) (hB : ∀ p, FB p ≤ (FB' p).comap fB)
    (hC : ∀ p, FC p ≤ (FC' p).comap fC) (hD : ∀ p, FD p ≤ (FD' p).comap fD) (r p : ℤ)
    (x : page dIn dOut FA FB FC r p) :
    pageDifferential dIn' dOut' dNext' FA' FB' FC' FD' h₁' h₂' r p
        (pageMap hIn hOut hA hB hC r p x) =
      pageMap hOut hNext hB hC hD r (p + r)
        (pageDifferential dIn dOut dNext FA FB FC FD h₁ h₂ r p x) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have h : dOut' (fB z) = fC (dOut z) := (LinearMap.congr_fun hOut z.1).symm
  exact congrArg Submodule.Quotient.mk (Subtype.ext h)

/-- A chain map that raises the filtration degree by one induces the zero map on every page. -/
theorem pageMap_eq_zero (hIn : fB ∘ₗ dIn = dIn' ∘ₗ fA) (hOut : fC ∘ₗ dOut = dOut' ∘ₗ fB)
    (hA : ∀ p, FA p ≤ (FA' p).comap fA) (hB : ∀ p, FB p ≤ (FB' p).comap fB)
    (hC : ∀ p, FC p ≤ (FC' p).comap fC) (hB₁ : ∀ p, FB p ≤ (FB' (p + 1)).comap fB) (r p : ℤ) :
    pageMap hIn hOut hA hB hC r p = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_left ⟨hB₁ p z.2.1, ?_⟩)
  have h := (cycles_le_comap hOut hB hC r p z.2).2
  have e : p + 1 + (r - 1) = p + r := by ring
  rw [e]
  exact h

end General

section Composition

variable {R : Type u} [Ring R] {A B C A' B' C' A'' B'' C'' : Type v}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B'] [AddCommGroup C'] [Module R C']
  [AddCommGroup A''] [Module R A''] [AddCommGroup B''] [Module R B''] [AddCommGroup C'']
  [Module R C'']
  {dIn : A →ₗ[R] B} {dOut : B →ₗ[R] C} {dIn' : A' →ₗ[R] B'} {dOut' : B' →ₗ[R] C'}
  {dIn'' : A'' →ₗ[R] B''} {dOut'' : B'' →ₗ[R] C''}
  {FA : ℤ → Submodule R A} {FB : ℤ → Submodule R B} {FC : ℤ → Submodule R C}
  {FA' : ℤ → Submodule R A'} {FB' : ℤ → Submodule R B'} {FC' : ℤ → Submodule R C'}
  {FA'' : ℤ → Submodule R A''} {FB'' : ℤ → Submodule R B''} {FC'' : ℤ → Submodule R C''}
  {fA : A →ₗ[R] A'} {fB : B →ₗ[R] B'} {fC : C →ₗ[R] C'}
  {gA : A' →ₗ[R] A''} {gB : B' →ₗ[R] B''} {gC : C' →ₗ[R] C''}

/-- A composite of maps of filtered complexes induces the composite of the induced maps. -/
theorem pageMap_comp (hIn : fB ∘ₗ dIn = dIn' ∘ₗ fA) (hOut : fC ∘ₗ dOut = dOut' ∘ₗ fB)
    (hA : ∀ p, FA p ≤ (FA' p).comap fA) (hB : ∀ p, FB p ≤ (FB' p).comap fB)
    (hC : ∀ p, FC p ≤ (FC' p).comap fC)
    (gIn : gB ∘ₗ dIn' = dIn'' ∘ₗ gA) (gOut : gC ∘ₗ dOut' = dOut'' ∘ₗ gB)
    (hA' : ∀ p, FA' p ≤ (FA'' p).comap gA) (hB' : ∀ p, FB' p ≤ (FB'' p).comap gB)
    (hC' : ∀ p, FC' p ≤ (FC'' p).comap gC)
    (kIn : (gB ∘ₗ fB) ∘ₗ dIn = dIn'' ∘ₗ (gA ∘ₗ fA))
    (kOut : (gC ∘ₗ fC) ∘ₗ dOut = dOut'' ∘ₗ (gB ∘ₗ fB))
    (kA : ∀ p, FA p ≤ (FA'' p).comap (gA ∘ₗ fA)) (kB : ∀ p, FB p ≤ (FB'' p).comap (gB ∘ₗ fB))
    (kC : ∀ p, FC p ≤ (FC'' p).comap (gC ∘ₗ fC)) (r p : ℤ) :
    pageMap kIn kOut kA kB kC r p =
      pageMap gIn gOut hA' hB' hC' r p ∘ₗ pageMap hIn hOut hA hB hC r p := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

end Composition

section Comparison

variable {R : Type u} [Ring R] {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {d : M →ₗ[R] M} {δ : N →ₗ[R] N} {F : ℤ → Submodule R M} {G : ℤ → Submodule R N}
  {f : M →ₗ[R] N}

/-- Membership in the denominator of `E_r^p`, written out. -/
theorem mem_boundaries_iff (d : M →ₗ[R] M) (F : ℤ → Submodule R M) (r p : ℤ) (z : M) :
    z ∈ boundaries d d F F F r p ↔
      ∃ u a, u ∈ F (p + 1) ∧ d u ∈ F (p + r) ∧ a ∈ F (p - r + 1) ∧ d a ∈ F p ∧ u + d a = z := by
  unfold boundaries cycles
  have e1 : p + 1 + (r - 1) = p + r := by ring
  have e2 : p - r + 1 + (r - 1) = p := by ring
  rw [e1, e2]
  constructor
  · intro h
    obtain ⟨u, hu, v, ⟨a, ha, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h
    exact ⟨u, a, hu.1, hu.2, ha.1, ha.2, rfl⟩
  · rintro ⟨u, a, h1, h2, h3, h4, rfl⟩
    exact Submodule.add_mem_sup ⟨h1, h2⟩ ⟨a, ⟨h3, h4⟩, rfl⟩

/-- The comparison theorem (Rasmussen, Lemma 6.1), for a filtered module with a differential: if
the maps `f_r` are isomorphisms, so are the maps `f_(r+1)`. -/
theorem bijective_pageMap_add_one (hd : d ∘ₗ d = 0) (hδ : δ ∘ₗ δ = 0) (hF : Antitone F)
    (hG : Antitone G) (h : f ∘ₗ d = δ ∘ₗ f) (hf : ∀ p, F p ≤ (G p).comap f) (r : ℤ)
    (hr : ∀ p, Function.Bijective (pageMap h h hf hf hf r p)) (p : ℤ) :
    Function.Bijective (pageMap h h hf hf hf (r + 1) p) := by
  have hdd : ∀ x, d (d x) = 0 := LinearMap.congr_fun hd
  have hδδ : ∀ x, δ (δ x) = 0 := LinearMap.congr_fun hδ
  have hfd : ∀ x, f (d x) = δ (f x) := LinearMap.congr_fun h
  -- injectivity and surjectivity on page `r`, on representatives
  have inj : ∀ p z, z ∈ F p → d z ∈ F (p + r) → f z ∈ boundaries δ δ G G G r p →
      z ∈ boundaries d d F F F r p := by
    intro p z hz hdz hfz
    have h0 : pageMap h h hf hf hf r p (Submodule.Quotient.mk ⟨z, hz, hdz⟩) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 hfz
    have h1 := (Submodule.Quotient.mk_eq_zero _).1 ((hr p).1 (h0.trans (map_zero _).symm))
    exact h1
  have surj : ∀ p z', z' ∈ G p → δ z' ∈ G (p + r) →
      ∃ z, z ∈ F p ∧ d z ∈ F (p + r) ∧ z' - f z ∈ boundaries δ δ G G G r p := by
    intro p z' hz hdz
    obtain ⟨x, hx⟩ := (hr p).2 (Submodule.Quotient.mk ⟨z', hz, hdz⟩)
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have h1 := (Submodule.Quotient.eq _).1 hx.symm
    exact ⟨z, z.2.1, z.2.2, h1⟩
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨z, hz, hdz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have h1 := (Submodule.Quotient.mk_eq_zero _).1 hx
    have hfz : f z ∈ boundaries δ δ G G G (r + 1) p := h1
    change d z ∈ F (p + (r + 1)) at hdz
    obtain ⟨u', a', hu', hdu', ha', hda', hsum⟩ := (mem_boundaries_iff _ _ _ _ _).1 hfz
    have e1 : p - (r + 1) + 1 = p - r := by ring
    rw [e1] at ha'
    obtain ⟨a, ha, hda, hb⟩ := surj (p - r) a' ha' (by rwa [sub_add_cancel])
    rw [sub_add_cancel] at hda
    obtain ⟨w', c', hw', hdw', -, -, hsum'⟩ := (mem_boundaries_iff _ _ _ _ _).1 hb
    rw [sub_add_cancel] at hdw'
    obtain ⟨v, c, hv, hdv, hc, hdc, hsum''⟩ := (mem_boundaries_iff _ _ _ _ _).1
      (inj p (z - d a) (sub_mem hz hda)
        (by rw [map_sub, hdd, sub_zero]; exact hF (by omega) hdz)
        ((mem_boundaries_iff _ _ _ _ _).2 ⟨u', w', hu', hG (by omega) hdu', hw', hdw', by
          have : δ w' = δ a' - f (d a) := by
            rw [hfd, ← map_sub, ← hsum', map_add, hδδ, add_zero]
          rw [this, map_sub, ← hsum]
          abel⟩))
    refine (Submodule.Quotient.mk_eq_zero _).2 ((mem_boundaries_iff _ _ _ _ _).2
      ⟨v, a + c, hv, ?_, ?_, ?_, ?_⟩)
    · have : d v = d z := by
        have e : v = z - d a - d c := by rw [← hsum'']; abel
        rw [e, map_sub, map_sub, hdd, hdd, sub_zero, sub_zero]
      rwa [this]
    · rw [e1]
      exact add_mem ha (hF (by omega) hc)
    · rw [map_add]
      exact add_mem hda hdc
    · have e : z = d a + (v + d c) := by rw [hsum'']; abel
      change v + d (a + c) = z
      rw [e, map_add]
      abel
  · intro y
    obtain ⟨⟨z', hz', hdz'⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    change δ z' ∈ G (p + (r + 1)) at hdz'
    obtain ⟨z, hz, hdz, hb⟩ := surj p z' hz' (hG (by omega) hdz')
    obtain ⟨v', c', hv', hdv', hc', hdc', hsum⟩ := (mem_boundaries_iff _ _ _ _ _).1 hb
    have e2 : f (d z) = δ z' - δ v' := by
      have : f z = z' - v' - δ c' := by
        have e : z' = f z + (v' + δ c') := by rw [hsum]; abel
        rw [e]; abel
      rw [hfd, this, map_sub, map_sub, hδδ, sub_zero]
    obtain ⟨w, y, hw, -, hy, hdy, hsum'⟩ := (mem_boundaries_iff _ _ _ _ _).1
      (inj (p + r) (d z) hdz (by rw [hdd]; exact zero_mem _)
        ((mem_boundaries_iff _ _ _ _ _).2 ⟨δ z', -v', hG (by omega) hdz',
          by rw [hδδ]; exact zero_mem _, neg_mem (hG (by omega) hv'),
          by rw [map_neg]; exact neg_mem hdv', by rw [e2, map_neg]; abel⟩))
    have e3 : d (z - y) = w := by rw [map_sub, ← hsum']; abel
    have hz₁ : z - y ∈ cycles d F F (r + 1) p :=
      ⟨sub_mem hz (hF (by omega) hy), by
        change d (z - y) ∈ F (p + (r + 1))
        rw [e3]; exact hF (by omega) hw⟩
    refine ⟨Submodule.Quotient.mk ⟨z - y, hz₁⟩, ((Submodule.Quotient.eq _).2 ?_).symm⟩
    refine (mem_boundaries_iff _ _ _ _ _).2 ⟨v' + f y, c', ?_, ?_, ?_, hdc', ?_⟩
    · exact add_mem hv' (hf _ (hF (by omega) hy))
    · have e4 : δ (v' + f y) = δ z' - f (d (z - y)) := by
        rw [map_add, map_sub, map_sub, e2, hfd]; abel
      rw [e4, e3]
      exact sub_mem hdz' (hf _ (hF (by omega) hw))
    · exact hG (by omega) hc'
    · change v' + f y + δ c' = z' - f (z - y)
      have e : z' = f z + (v' + δ c') := by rw [hsum]; abel
      rw [map_sub, e]
      abel

end Comparison

section Plane

/-- A computed value. On the plane with the differential `(x, y) ↦ (0, x)`, filtered by
`plane ⊇ axis ⊇ 0`, multiplication by `3` respects the filtration and induces on the term `E_1^0`
multiplication by `3`, which is not the zero map. -/
theorem exists_pageMap_eq_three_smul :
    ∃ (f : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ) (h : f ∘ₗ shiftMap = shiftMap ∘ₗ f)
      (hF : ∀ p, stepFiltration 1 p ≤ (stepFiltration 1 p).comap f),
      (∀ z, f z = (3 : ℚ) • z) ∧ pageMap h h hF hF hF 1 0 = (3 : ℚ) • LinearMap.id ∧
        pageMap h h hF hF hF 1 0 ≠ 0 := by
  refine ⟨(3 : ℚ) • LinearMap.id, LinearMap.ext fun z => (map_smul shiftMap (3 : ℚ) z).symm,
    fun p z hz => ?_, fun _ => rfl, ?_, fun h0 => ?_⟩
  · have h := (stepFiltration 1 p).smul_mem (3 : ℚ) hz
    exact h
  · refine LinearMap.ext fun x => ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl
  · have hz : ((1 : ℚ), (0 : ℚ)) ∈ cycles shiftMap (stepFiltration 1) (stepFiltration 1) 1 0 :=
      ⟨⟨fun h => absurd h (lt_irrefl 0), fun _ => rfl⟩,
        ⟨fun _ => rfl, fun h => absurd h (by norm_num)⟩⟩
    have h1 := LinearMap.congr_fun h0 (Submodule.Quotient.mk ⟨_, hz⟩)
    have h2 := (Submodule.Quotient.mk_eq_zero _).1 h1
    obtain ⟨u, a, hu, -, ha, -, hsum⟩ := (mem_boundaries_iff _ _ _ _ _).1 h2
    have h3 := congrArg Prod.fst hsum
    have h4 : u.1 = 0 := hu.1 (by norm_num)
    simp [shiftMap_apply, h4] at h3

/-- An isomorphism of complexes that respects the filtrations need not induce isomorphisms of the
pages: the identity of the plane, from the filtration `plane ⊇ axis ⊇ 0` to the filtration
`plane ⊇ axis ⊇ axis ⊇ 0`, induces a map on `E_1^1` that is not injective. -/
theorem exists_not_injective_pageMap_id :
    ∃ (h : LinearMap.id ∘ₗ shiftMap = shiftMap ∘ₗ LinearMap.id)
      (hF : ∀ p, stepFiltration 1 p ≤ (stepFiltration 2 p).comap LinearMap.id),
      ¬ Function.Injective (pageMap h h hF hF hF 1 1) := by
  refine ⟨rfl, fun p z hz => ⟨hz.1, fun h => hz.2 (by omega)⟩, fun hinj => ?_⟩
  have hz : ((0 : ℚ), (1 : ℚ)) ∈ cycles shiftMap (stepFiltration 1) (stepFiltration 1) 1 1 :=
    ⟨⟨fun _ => rfl, fun h => absurd h (by norm_num)⟩, ⟨fun _ => rfl, fun _ => rfl⟩⟩
  have h1 := hinj (a₁ := Submodule.Quotient.mk ⟨_, hz⟩) (a₂ := 0) (by
    rw [map_zero]
    refine (Submodule.Quotient.mk_eq_zero _).2 ((mem_boundaries_iff _ _ _ _ _).2
      ⟨(0, 1), 0, ⟨fun _ => rfl, fun h => absurd h (by norm_num)⟩, ?_, zero_mem _, ?_, ?_⟩)
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · rw [map_zero]; exact zero_mem _
    · rw [map_zero, add_zero]; rfl)
  have h2 := (Submodule.Quotient.mk_eq_zero _).1 h1
  obtain ⟨u, a, hu, -, ha, hda, hsum⟩ := (mem_boundaries_iff _ _ _ _ _).1 h2
  have h3 := congrArg Prod.snd hsum
  have h4 : u.2 = 0 := hu.2 (by norm_num)
  have h5 : a.1 = 0 := ha.1 (by norm_num)
  simp [shiftMap_apply, h4, h5] at h3

end Plane

end Published.SpectralSequence.Sanity
