/-
Tests of the classes in the pages of the spectral sequence of a filtered complex.
-/
import Canon.StandardForms.BatsonSeed
import Canon.Lemmas.FloerAnalysis.ALG.RankInequality
import Mathlib.Algebra.Module.Pi

/-!
# Tests for classes in the pages

Every element of a page is such a class; a class vanishes exactly for the elements divided out;
the classes are additive and their differential is the class of the image.  In a complex with
zero maps whose filtration has the two steps `R ⊇ 0` the class of a number stands for it; in the
complex `(a, b) ↦ (0, a)` with three steps the first differential pairs two non-zero classes and
the image has class zero on the second page.  In every degree the class in the term of index
`0` is the class in the associated graded module, and with zero maps so is the class on every
page; in the complex with two steps the class of `1` survives to every page.

The homology of a page is the next page, class by class; for filtrations of finite length the
classes on a page far out are those of the limit term, and elements whose classes form bases there
are as many as the dimension of the homology.  A map of filtered complexes induces the map of the
pages that sends classes to the classes of the images.  For the cellular cochains of the real
projective plane, filtered by skeleta, the class of the `2`-cell has infinite order on the first
page and order two on every later one.
-/

namespace StandardForms.BatsonSeed.Sanity

open FilteredComplex

variable {R A B C D : Type*} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (dNext : C →ₗ[R] D) (FA : ℤ → Submodule R A)
  (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) (FD : ℤ → Submodule R D) (r p : ℤ)

/-- Every element of a page is a class. -/
theorem pageClass_surjective (z : page dIn dOut FA FB FC r p) :
    ∃ x hx hdx, pageClass dIn dOut FA FB FC r p x hx hdx = z := by
  obtain ⟨⟨x, hx, hdx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  exact ⟨x, hx, hdx, rfl⟩

/-- The classes of two elements add up to the class of the sum. -/
theorem pageClass_add (x y : B) (hx : x ∈ FB p) (hdx : dOut x ∈ FC (p + r)) (hy : y ∈ FB p)
    (hdy : dOut y ∈ FC (p + r)) :
    pageClass dIn dOut FA FB FC r p (x + y) (add_mem hx hy)
        (by rw [map_add]; exact add_mem hdx hdy) =
      pageClass dIn dOut FA FB FC r p x hx hdx + pageClass dIn dOut FA FB FC r p y hy hdy :=
  rfl

/-- A class vanishes exactly for the elements that are divided out. -/
theorem pageClass_eq_zero_iff (x : B) (hx : x ∈ FB p) (hdx : dOut x ∈ FC (p + r)) :
    pageClass dIn dOut FA FB FC r p x hx hdx = 0 ↔
      x ∈ boundaries dIn dOut FA FB FC r p :=
  Submodule.Quotient.mk_eq_zero _

/-- The differential of the class of `x` is the class of the image of `x`. -/
theorem pageDifferential_pageClass (hIn : dOut ∘ₗ dIn = 0) (hOut : dNext ∘ₗ dOut = 0) (x : B)
    (hx : x ∈ FB p) (hdx : dOut x ∈ FC (p + r)) :
    pageDifferential dIn dOut dNext FA FB FC FD hIn hOut r p
        (pageClass dIn dOut FA FB FC r p x hx hdx) =
      pageClass dOut dNext FB FC FD r (p + r) (dOut x) hdx
        (by
          have h : dNext (dOut x) = 0 := LinearMap.congr_fun hOut x
          rw [h]; exact zero_mem _) :=
  rfl

/-- Two elements have the same class exactly when their difference is divided out. -/
theorem pageClass_eq_iff (x y : B) (hx : x ∈ FB p) (hdx : dOut x ∈ FC (p + r)) (hy : y ∈ FB p)
    (hdy : dOut y ∈ FC (p + r)) :
    pageClass dIn dOut FA FB FC r p x hx hdx = pageClass dIn dOut FA FB FC r p y hy hdy ↔
      x - y ∈ boundaries dIn dOut FA FB FC r p :=
  (Submodule.Quotient.eq _).trans Iff.rfl

/-- On the term of index `0` of a filtered complex the classes are those of the associated graded
module: a class vanishes exactly for the elements of the next filtration step. -/
theorem pageClass_zero_eq_zero_iff (hB : Antitone FB) (hIn : ∀ q, (FA q).map dIn ≤ FB q)
    (hOut : ∀ q, (FB q).map dOut ≤ FC q) (hC : Antitone FC) (x : B) (hx : x ∈ FB p)
    (hdx : dOut x ∈ FC (p + 0)) :
    pageClass dIn dOut FA FB FC 0 p x hx hdx = 0 ↔ x ∈ FB (p + 1) := by
  rw [pageClass_eq_zero_iff]
  simp only [boundaries, cycles]
  refine ⟨fun h => ?_, fun h => Submodule.mem_sup_left ⟨h, ?_⟩⟩
  · refine (sup_le inf_le_left ?_ : _ ≤ FB (p + 1)) h
    rintro _ ⟨a, ha, rfl⟩
    exact hB (by omega) (hIn _ (Submodule.mem_map_of_mem ha.1))
  · exact hC (by omega) (hOut _ (Submodule.mem_map_of_mem h))

/-- With zero maps the classes on every page are those of the associated graded module. -/
theorem pageClass_zero_maps_eq_zero_iff (x : B) (hx : x ∈ FB p)
    (hdx : (0 : B →ₗ[R] C) x ∈ FC (p + r)) :
    pageClass (0 : A →ₗ[R] B) (0 : B →ₗ[R] C) FA FB FC r p x hx hdx = 0 ↔ x ∈ FB (p + 1) := by
  rw [pageClass_eq_zero_iff]
  simp [boundaries, cycles]

section Homology

variable {Z : Type*} [AddCommGroup Z] [Module R Z] (dFirst : Z →ₗ[R] A) (FZ : ℤ → Submodule R Z)

/-- An element of `Z_(r+1)^p` is one of `Z_r^p`, the filtration decreasing. -/
theorem mem_of_mem_succ {FC : ℤ → Submodule R C} (hC : Antitone FC) {r p : ℤ} {y : C}
    (hy : y ∈ FC (p + (r + 1))) : y ∈ FC (p + r) :=
  hC (by omega) hy

/-- The differential kills a class exactly when the class has a representative whose image lies
one step deeper in the filtration. -/
theorem pageDifferential_pageClass_eq_zero_iff (hIn : dOut ∘ₗ dIn = 0) (hOut : dNext ∘ₗ dOut = 0)
    (hB : Antitone FB) (hC : Antitone FC) (x : B) (hx : x ∈ FB p) (hdx : dOut x ∈ FC (p + r)) :
    pageDifferential dIn dOut dNext FA FB FC FD hIn hOut r p
        (pageClass dIn dOut FA FB FC r p x hx hdx) = 0 ↔
      ∃ (y : B) (hy : y ∈ FB p) (hdy : dOut y ∈ FC (p + (r + 1))),
        pageClass dIn dOut FA FB FC r p y hy (mem_of_mem_succ hC hdy) =
          pageClass dIn dOut FA FB FC r p x hx hdx := by
  rw [pageDifferential_pageClass, pageClass_eq_zero_iff, mem_boundaries]
  simp only [pageClass_eq_iff, mem_boundaries]
  have h0 : ∀ a, dOut (dIn a) = 0 := fun a => LinearMap.congr_fun hIn a
  constructor
  · rintro ⟨u, b, hu, -, hb, hdb, h⟩
    have hb' : b ∈ FB (p + 1) := by rwa [show p + r - r + 1 = p + 1 by ring] at hb
    refine ⟨x - b, sub_mem hx (hB (by omega) hb'), ?_, -b, 0, neg_mem hb', ?_, zero_mem _, ?_, ?_⟩
    · rw [map_sub, h, add_sub_cancel_right, show p + (r + 1) = p + r + 1 by ring]
      exact hu
    · rw [map_neg]; exact neg_mem hdb
    · rw [map_zero]; exact zero_mem _
    · rw [map_zero]; abel
  · rintro ⟨y, hy, hdy, a, b, ha, hda, hb, hdb, h⟩
    have hx' : x = y - a - dIn b := by rw [sub_sub, ← h]; abel
    refine ⟨dOut y, -a, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [show p + r + 1 = p + (r + 1) by ring]
    · rw [show dNext (dOut y) = 0 from LinearMap.congr_fun hOut y]; exact zero_mem _
    · rw [show p + r - r + 1 = p + 1 by ring]; exact neg_mem ha
    · rw [map_neg]; exact neg_mem hda
    · rw [hx', map_sub, map_sub, h0, map_neg]; abel

/-- An element of `Z_(r+1)` has class zero on the page `r + 1` exactly when its class on the page
`r` lies in the image of the differential. -/
theorem pageClass_succ_eq_zero_iff (hFirst : dIn ∘ₗ dFirst = 0) (hIn : dOut ∘ₗ dIn = 0)
    (hA : Antitone FA) (hC : Antitone FC) (x : B) (hx : x ∈ FB (p + r))
    (hdx : dOut x ∈ FC (p + r + (r + 1))) :
    pageClass dIn dOut FA FB FC (r + 1) (p + r) x hx hdx = 0 ↔
      pageClass dIn dOut FA FB FC r (p + r) x hx (mem_of_mem_succ hC hdx) ∈
        LinearMap.range (pageDifferential dFirst dIn dOut FZ FA FB FC hFirst hIn r p) := by
  have h0 : ∀ a, dOut (dIn a) = 0 := fun a => LinearMap.congr_fun hIn a
  rw [pageClass_eq_zero_iff, mem_boundaries]
  constructor
  · rintro ⟨u, b, hu, hdu, hb, hdb, h⟩
    rw [show p + r - (r + 1) + 1 = p by ring] at hb
    refine ⟨pageClass dFirst dIn FZ FA FB r p b hb hdb, ?_⟩
    rw [pageDifferential_pageClass, pageClass_eq_iff, mem_boundaries]
    refine ⟨-u, 0, neg_mem hu, ?_, zero_mem _, ?_, ?_⟩
    · rw [map_neg]; exact neg_mem (mem_of_mem_succ hC hdu)
    · rw [map_zero]; exact zero_mem _
    · rw [h, map_zero]; abel
  · rintro ⟨z, hz⟩
    obtain ⟨b, hb, hdb, rfl⟩ := pageClass_surjective dFirst dIn FZ FA FB r p z
    rw [pageDifferential_pageClass, pageClass_eq_iff, mem_boundaries] at hz
    obtain ⟨u, a, hu, -, ha, hda, h⟩ := hz
    rw [show p + r - r + 1 = p + 1 by ring] at ha
    have hx' : x = -u + dIn (b - a) := by
      rw [map_sub, ← sub_eq_iff_eq_add'.2 h]; abel
    refine ⟨-u, b - a, neg_mem hu, ?_, ?_, ?_, hx'⟩
    · rw [show dOut (-u) = dOut x by rw [hx', map_add, h0, add_zero]]
      exact hdx
    · rw [show p + r - (r + 1) + 1 = p by ring]
      exact sub_mem hb (hA (by omega) ha)
    · rw [map_sub]; exact sub_mem hdb hda

/-- Two linear maps onto modules that have the same kernel differ by an isomorphism. -/
theorem exists_linearEquiv_of_ker_eq {M N P : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] (f : M →ₗ[R] N) (g : M →ₗ[R] P)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ m, f m = 0 ↔ g m = 0) : ∃ e : N ≃ₗ[R] P, ∀ m, e (f m) = g m := by
  have hk : LinearMap.ker f = LinearMap.ker g := Submodule.ext h
  refine ⟨(f.quotKerEquivOfSurjective hf).symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans (g.quotKerEquivOfSurjective hg)), fun m => ?_⟩
  rw [LinearEquiv.trans_apply, ← f.quotKerEquivOfSurjective_apply_mk hf,
    LinearEquiv.symm_apply_apply]
  rfl

/-- **The homology of a page is the next page, class by class.**  An isomorphism from the kernel
of the differential `d_r` modulo the image of `d_r` onto the term of the page `r + 1` carries the
class of the class of `x` to the class of `x`. -/
theorem exists_homology_equiv_page_succ (hFirst : dIn ∘ₗ dFirst = 0) (hIn : dOut ∘ₗ dIn = 0)
    (hOut : dNext ∘ₗ dOut = 0) (hA : Antitone FA) (hB : Antitone FB) (hC : Antitone FC) :
    ∃ e : (↥(LinearMap.ker (pageDifferential dIn dOut dNext FA FB FC FD hIn hOut r (p + r))) ⧸
          (LinearMap.range
            (pageDifferential dFirst dIn dOut FZ FA FB FC hFirst hIn r p)).submoduleOf _) ≃ₗ[R]
        page dIn dOut FA FB FC (r + 1) (p + r),
      ∀ (x : B) (hx : x ∈ FB (p + r)) (hdx : dOut x ∈ FC (p + r + (r + 1)))
        (h : pageClass dIn dOut FA FB FC r (p + r) x hx (mem_of_mem_succ hC hdx) ∈
          LinearMap.ker (pageDifferential dIn dOut dNext FA FB FC FD hIn hOut r (p + r))),
        e (Submodule.Quotient.mk ⟨_, h⟩) =
          pageClass dIn dOut FA FB FC (r + 1) (p + r) x hx hdx := by
  set K := LinearMap.ker (pageDifferential dIn dOut dNext FA FB FC FD hIn hOut r (p + r))
  have hle : cycles dOut FB FC (r + 1) (p + r) ≤ cycles dOut FB FC r (p + r) :=
    fun y hy => ⟨hy.1, mem_of_mem_succ hC hy.2⟩
  have hK : ∀ y : ↥(cycles dOut FB FC (r + 1) (p + r)),
      pageClass dIn dOut FA FB FC r (p + r) y y.2.1 (mem_of_mem_succ hC y.2.2) ∈ K := fun y =>
    (pageDifferential_pageClass_eq_zero_iff dIn dOut dNext FA FB FC FD r _ hIn hOut hB hC y y.2.1
      (mem_of_mem_succ hC y.2.2)).2 ⟨y, y.2.1, y.2.2, rfl⟩
  let f : ↥(cycles dOut FB FC (r + 1) (p + r)) →ₗ[R] (↥K ⧸ (LinearMap.range
      (pageDifferential dFirst dIn dOut FZ FA FB FC hFirst hIn r p)).submoduleOf K) :=
    (Submodule.mkQ _).comp
      (((Submodule.mkQ _).comp (Submodule.inclusion hle)).codRestrict K hK)
  have hf : Function.Surjective f := fun z => by
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨x, hx, hdx, rfl⟩ := pageClass_surjective dIn dOut FA FB FC r (p + r) z
    obtain ⟨y, hy, hdy, h⟩ := (pageDifferential_pageClass_eq_zero_iff dIn dOut dNext FA FB FC FD
      r _ hIn hOut hB hC x hx hdx).1 hz
    exact ⟨⟨y, hy, hdy⟩, congrArg Submodule.Quotient.mk (Subtype.ext h)⟩
  obtain ⟨e, he⟩ := exists_linearEquiv_of_ker_eq f
    (Submodule.mkQ ((boundaries dIn dOut FA FB FC (r + 1) (p + r)).submoduleOf _)) hf
    (Submodule.mkQ_surjective _) fun y => (Submodule.Quotient.mk_eq_zero _).trans
      (pageClass_succ_eq_zero_iff dIn dOut FA FB FC r p dFirst FZ hFirst hIn hA hC y y.2.1
        y.2.2).symm
  exact ⟨e, fun x hx hdx h => he ⟨x, hx, hdx⟩⟩

/-- **The limit term.**  For a filtered complex with filtrations of finite length and a page far
out the classes are those of the limit term `E_∞^p`: an isomorphism carries the class of every
permanent cycle `x` to the class of `x`. -/
theorem exists_page_equiv_pageInfty (hd : dOut ∘ₗ dIn = 0) (hA : Antitone FA) (hB : Antitone FB)
    (hC : Antitone FC) {s t : ℤ} (ht : FA t = ⊤) (hs : FC s = ⊥) (h1 : s ≤ p + r)
    (h2 : p - r + 1 ≤ t) :
    ∃ e : page dIn dOut FA FB FC r p ≃ₗ[R] pageInfty dIn dOut FA FB FC p,
      ∀ (x : B) (hx : x ∈ FB p) (hdx : dOut x ∈ FC (p + r))
        (h : x ∈ ⨅ r : ℕ, (cycles dOut FB FC r p ⊔ FB (p + 1))),
        e (pageClass dIn dOut FA FB FC r p x hx hdx) = Submodule.Quotient.mk ⟨x, h⟩ := by
  have hbot : ∀ q, s ≤ q → FC q = ⊥ := fun q hq => eq_bot_iff.2 (hs ▸ hC hq)
  have htop : ∀ q, q ≤ t → FA q = ⊤ := fun q hq => eq_top_iff.2 (ht ▸ hA hq)
  obtain ⟨e, he⟩ := exists_subquotient_congr (M := cycles dOut FB FC r p)
    (M' := FB p ⊓ LinearMap.ker dOut) (N := boundaries dIn dOut FA FB FC r p)
    (N' := (FB (p + 1) ⊓ LinearMap.ker dOut) ⊔ (FB p ⊓ (FA t).map dIn))
    (by
      ext y
      rw [mem_cycles, hbot _ h1]
      rfl)
    (by
      ext y
      rw [mem_boundaries, hbot _ h1, htop _ h2, Submodule.mem_sup, ht]
      constructor
      · rintro ⟨a, b, ha, hda, -, hb, rfl⟩
        exact ⟨a, ⟨ha, hda⟩, dIn b, ⟨hb, b, trivial, rfl⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hda⟩, _, ⟨hb, b, -, rfl⟩, rfl⟩
        exact ⟨a, b, ha, hda, trivial, hb, rfl⟩)
  obtain ⟨e', he'⟩ := exists_pageInfty_equiv_cycles dIn dOut FA FB FC hd hA hB hC
    (fun q hq => (htop q hq).trans ht.symm) hs p
  refine ⟨e.trans e'.symm, fun x hx hdx h => ?_⟩
  have hx0 : dOut x = 0 := (Submodule.mem_bot R).1 (hbot _ h1 ▸ hdx)
  refine (congrArg e'.symm (he ⟨x, hx, hdx⟩ ⟨x, hx, hx0⟩ rfl)).trans ?_
  rw [LinearEquiv.symm_apply_eq]
  exact (he' ⟨x, h⟩ ⟨x, hx, hx0⟩ rfl).symm

end Homology

section Map

variable {A' B' C' D' : Type*} [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B']
  [AddCommGroup C'] [Module R C'] [AddCommGroup D'] [Module R D'] (dIn' : A' →ₗ[R] B')
  (dOut' : B' →ₗ[R] C') (dNext' : C' →ₗ[R] D') (FA' : ℤ → Submodule R A')
  (FB' : ℤ → Submodule R B') (FC' : ℤ → Submodule R C') (FD' : ℤ → Submodule R D')

/-- **The induced map of the pages.**  A map of filtered complexes induces exactly one map of the
terms that sends the class of every element to the class of its image. -/
theorem existsUnique_map_page (fA : A →ₗ[R] A') (fB : B →ₗ[R] B') (fC : C →ₗ[R] C')
    (hAB : ∀ a, fB (dIn a) = dIn' (fA a)) (hBC : ∀ b, fC (dOut b) = dOut' (fB b))
    (hA : ∀ q, ∀ a ∈ FA q, fA a ∈ FA' q) (hB : ∀ q, ∀ b ∈ FB q, fB b ∈ FB' q)
    (hC : ∀ q, ∀ c ∈ FC q, fC c ∈ FC' q) :
    ∃! g : page dIn dOut FA FB FC r p →ₗ[R] page dIn' dOut' FA' FB' FC' r p,
      ∀ (x : B) (hx : x ∈ FB p) (hdx : dOut x ∈ FC (p + r)),
        g (pageClass dIn dOut FA FB FC r p x hx hdx) =
          pageClass dIn' dOut' FA' FB' FC' r p (fB x) (hB p x hx) (hBC x ▸ hC _ _ hdx) := by
  have hcyc : ∀ q s, ∀ x ∈ cycles dOut FB FC s q, fB x ∈ cycles dOut' FB' FC' s q :=
    fun q s x hx => ⟨hB q x hx.1, show dOut' (fB x) ∈ FC' (q + s) from hBC x ▸ hC _ _ hx.2⟩
  refine ⟨Submodule.mapQ _ _ (fB.restrict (hcyc p r)) ?_, fun x hx hdx => rfl, fun g hg => ?_⟩
  · rintro ⟨x, hx⟩ h
    obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := mem_boundaries.1 h
    refine mem_boundaries.2 ⟨fB a, fA b, hB _ _ h1, hBC a ▸ hC _ _ h2, hA _ _ h3,
      hAB b ▸ hB _ _ h4, ?_⟩
    rw [← hAB, ← map_add]
    exact congrArg fB h5
  · refine LinearMap.ext fun z => ?_
    obtain ⟨x, hx, hdx, rfl⟩ := pageClass_surjective dIn dOut FA FB FC r p z
    exact hg x hx hdx

/-- The induced maps commute with the differentials of the pages. -/
theorem map_pageDifferential (hIn : dOut ∘ₗ dIn = 0) (hOut : dNext ∘ₗ dOut = 0)
    (hIn' : dOut' ∘ₗ dIn' = 0) (hOut' : dNext' ∘ₗ dOut' = 0) (fB : B →ₗ[R] B') (fC : C →ₗ[R] C')
    (hBC : ∀ b, fC (dOut b) = dOut' (fB b)) (hB : ∀ q, ∀ b ∈ FB q, fB b ∈ FB' q)
    (hC : ∀ q, ∀ c ∈ FC q, fC c ∈ FC' q)
    (g : page dIn dOut FA FB FC r p →ₗ[R] page dIn' dOut' FA' FB' FC' r p)
    (k : page dOut dNext FB FC FD r (p + r) →ₗ[R] page dOut' dNext' FB' FC' FD' r (p + r))
    (hg : ∀ x hx hdx, g (pageClass dIn dOut FA FB FC r p x hx hdx) =
      pageClass dIn' dOut' FA' FB' FC' r p (fB x) (hB p x hx) (hBC x ▸ hC _ _ hdx))
    (hk : ∀ y hy hdy hdy', k (pageClass dOut dNext FB FC FD r (p + r) y hy hdy) =
      pageClass dOut' dNext' FB' FC' FD' r (p + r) (fC y) (hC _ y hy) hdy')
    (z : page dIn dOut FA FB FC r p) :
    k (pageDifferential dIn dOut dNext FA FB FC FD hIn hOut r p z) =
      pageDifferential dIn' dOut' dNext' FA' FB' FC' FD' hIn' hOut' r p (g z) := by
  obtain ⟨x, hx, hdx, rfl⟩ := pageClass_surjective dIn dOut FA FB FC r p z
  have h0 : dNext' (fC (dOut x)) = 0 := by
    rw [hBC]; exact LinearMap.congr_fun hOut' (fB x)
  rw [hg, pageDifferential_pageClass, pageDifferential_pageClass,
    hk _ _ _ (h0 ▸ zero_mem _), pageClass_eq_iff, hBC, sub_self]
  exact zero_mem _

end Map

/-- **The rank of the homology.**  If on a page far out the classes of finitely many elements are
linearly independent and span every term, then the dimension of the homology is the number of
these elements. -/
theorem finrank_homology_eq_card {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (d : V →ₗ[K] V) (hd : d ∘ₗ d = 0) (F : ℤ → Submodule K V) (hF : ∀ q, F (q + 1) ≤ F q)
    {a b : ℤ} (ha : F a = ⊤) (hb : F b = ⊥) (r : ℤ) (hr : b - a ≤ r) (ι : ℤ → Type) [∀ p, Fintype (ι p)]
    (x : ∀ p, ι p → V) (hx : ∀ p i, x p i ∈ F p) (hdx : ∀ p i, d (x p i) ∈ F (p + r))
    (hli : ∀ p, LinearIndependent K fun i =>
      pageClass d d F F F r p (x p i) (hx p i) (hdx p i))
    (hsp : ∀ p, ⊤ ≤ Submodule.span K (Set.range fun i =>
      pageClass d d F F F r p (x p i) (hx p i) (hdx p i))) :
    Module.finrank K (↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) =
      ∑ p ∈ Finset.Ico a b, Fintype.card (ι p) := by
  have := fun p => Module.Finite.of_basis (Module.Basis.mk (hli p) (hsp p))
  rw [FloerAnalysis.finrank_homology_eq_sum_page hd hF ha hb r hr]
  exact Finset.sum_congr rfl fun p _ =>
    Module.finrank_eq_card_basis (Module.Basis.mk (hli p) (hsp p))

/-- The steps `ℤ` at indices at most `0` and `0` above. -/
def twoSteps (p : ℤ) : Submodule ℤ ℤ := if p ≤ 0 then ⊤ else ⊥

/-- Example: with zero maps the class of `1` at degree `0` of the first page is not zero. -/
theorem pageClass_one_ne_zero :
    pageClass (0 : ℤ →ₗ[ℤ] ℤ) (0 : ℤ →ₗ[ℤ] ℤ) twoSteps twoSteps twoSteps 1 0 1
      (by simp [twoSteps]) (by simp) ≠ 0 := by
  rw [Ne, pageClass_eq_zero_iff]
  simp [boundaries, cycles, twoSteps]

/-- With zero maps the class of `1` at degree `0` is not zero on any page. -/
theorem pageClass_one_ne_zero_of_page (r : ℤ) :
    pageClass (0 : ℤ →ₗ[ℤ] ℤ) (0 : ℤ →ₗ[ℤ] ℤ) twoSteps twoSteps twoSteps r 0 1
      (by simp [twoSteps]) (by simp) ≠ 0 := by
  rw [Ne, pageClass_zero_maps_eq_zero_iff]
  simp [twoSteps]

/-- The number that an element of degree `0` of the first page of that complex stands for. -/
def value : page (0 : ℤ →ₗ[ℤ] ℤ) (0 : ℤ →ₗ[ℤ] ℤ) twoSteps twoSteps twoSteps 1 0 →ₗ[ℤ] ℤ :=
  Submodule.liftQ _ (cycles (0 : ℤ →ₗ[ℤ] ℤ) twoSteps twoSteps 1 0).subtype (by
    rintro ⟨x, hx⟩ h
    change x ∈ boundaries _ _ _ _ _ _ _ at h
    change x = 0
    simpa [boundaries, cycles, twoSteps] using h)

/-- Value: in that complex the class of a number stands for this number, with its sign. -/
theorem value_pageClass (x : ℤ) (hx : x ∈ twoSteps 0)
    (hdx : (0 : ℤ →ₗ[ℤ] ℤ) x ∈ twoSteps (0 + 1)) :
    value (pageClass (0 : ℤ →ₗ[ℤ] ℤ) (0 : ℤ →ₗ[ℤ] ℤ) twoSteps twoSteps twoSteps 1 0 x hx hdx) =
      x :=
  rfl

/-- The map `(a, b) ↦ (0, a)` of `ℤ × ℤ`, whose square is zero. -/
def shift : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ := (LinearMap.inr ℤ ℤ ℤ).comp (LinearMap.fst ℤ ℤ ℤ)

theorem shift_apply (x : ℤ × ℤ) : shift x = (0, x.1) := rfl

theorem shift_comp_shift : shift ∘ₗ shift = 0 := by
  apply LinearMap.ext
  intro x
  simp [shift_apply]

/-- The steps `ℤ × ℤ ⊇ 0 × ℤ ⊇ 0` at the indices at most `0`, `1` and above. -/
def threeSteps (p : ℤ) : Submodule ℤ (ℤ × ℤ) :=
  if p ≤ 0 then ⊤ else if p ≤ 1 then LinearMap.ker (LinearMap.fst ℤ ℤ ℤ) else ⊥

/-- Example with a non-zero differential: on the first page the class of `(1, 0)` at degree `0`
and that of its image `(0, 1)` at degree `1` are not zero. -/
theorem pageClass_shift_ne_zero :
    pageClass shift shift threeSteps threeSteps threeSteps 1 0 (1, 0) (by simp [threeSteps])
        (by simp [threeSteps, shift_apply]) ≠ 0 ∧
      pageClass shift shift threeSteps threeSteps threeSteps 1 1 (0, 1) (by simp [threeSteps])
        (by simp [threeSteps, shift_apply]) ≠ 0 := by
  constructor <;> refine mt (pageClass_eq_zero_iff _ _ _ _ _ _ _ _ _ _).1 ?_
  · intro h
    obtain ⟨u, hu, v, hv, e⟩ := Submodule.mem_sup.1 h
    obtain ⟨a, -, rfl⟩ := hv
    have h1 : u.1 = 0 := by simpa [threeSteps] using hu.1
    have := congrArg Prod.fst e
    simp [shift_apply, h1] at this
  · intro h
    obtain ⟨u, hu, v, hv, e⟩ := Submodule.mem_sup.1 h
    obtain ⟨a, ha, rfl⟩ := hv
    have h1 : u = 0 := by simpa [threeSteps] using hu.1
    have h2 : a.1 = 0 := by simpa [threeSteps] using ha.1
    rw [h1, zero_add, shift_apply, h2] at e
    exact absurd (congrArg Prod.snd e) (by simp)

/-- The differential of the first page sends the class of `(1, 0)` to that of `(0, 1)`. -/
theorem pageDifferential_shift :
    pageDifferential shift shift shift threeSteps threeSteps threeSteps threeSteps shift_comp_shift
        shift_comp_shift 1 0
        (pageClass shift shift threeSteps threeSteps threeSteps 1 0 (1, 0) (by simp [threeSteps])
          (by simp [threeSteps, shift_apply])) =
      pageClass shift shift threeSteps threeSteps threeSteps 1 (0 + 1) (0, 1)
        (by simp [threeSteps]) (by simp [threeSteps, shift_apply]) :=
  rfl

/-- On the second page the class of the image `(0, 1)` is zero. -/
theorem pageClass_shift_eq_zero :
    pageClass shift shift threeSteps threeSteps threeSteps 2 1 (0, 1) (by simp [threeSteps])
      (by simp [threeSteps, shift_apply]) = 0 := by
  refine (pageClass_eq_zero_iff _ _ _ _ _ _ _ _ _ _).2 ?_
  refine Submodule.mem_sup_right ⟨(1, 0), ⟨?_, ?_⟩, rfl⟩
  · simp [threeSteps]
  · simp [threeSteps, shift_apply]

/-- Elements that are no cycles have classes: at degree `0` of the first page of that complex some
class is not zero, while every cycle of degree `0` has class zero. -/
theorem exists_pageClass_shift_ne_zero :
    ∃ x hx hdx, pageClass shift shift threeSteps threeSteps threeSteps 1 0 x hx hdx ≠ 0 :=
  ⟨(1, 0), by simp [threeSteps], by simp [threeSteps, shift_apply], pageClass_shift_ne_zero.1⟩

/-- The cellular cochains `(a, b, c) ↦ (0, 0, 2b)` of the real projective plane with one cell in
each of the dimensions `0`, `1` and `2`. -/
def projectivePlane : ℤ × ℤ × ℤ →ₗ[ℤ] ℤ × ℤ × ℤ where
  toFun x := (0, 0, 2 * x.2.1)
  map_add' x y := by simp [mul_add]
  map_smul' n x := by simp [mul_left_comm]

theorem projectivePlane_apply (x : ℤ × ℤ × ℤ) : projectivePlane x = (0, 0, 2 * x.2.1) := rfl

theorem projectivePlane_comp : projectivePlane ∘ₗ projectivePlane = 0 := rfl

/-- The filtration by skeleta: the step `p` consists of the cochains that vanish on the cells of
dimension less than `p`. -/
def skeleta (p : ℤ) : Submodule ℤ (ℤ × ℤ × ℤ) where
  carrier := {x | (0 < p → x.1 = 0) ∧ (1 < p → x.2.1 = 0) ∧ (2 < p → x.2.2 = 0)}
  add_mem' {x y} hx hy := ⟨fun h => by simp [hx.1 h, hy.1 h],
    fun h => by simp [hx.2.1 h, hy.2.1 h], fun h => by simp [hx.2.2 h, hy.2.2 h]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  smul_mem' n x hx := ⟨fun h => by simp [hx.1 h], fun h => by simp [hx.2.1 h],
    fun h => by simp [hx.2.2 h]⟩

theorem mem_skeleta {p : ℤ} {x : ℤ × ℤ × ℤ} :
    x ∈ skeleta p ↔ (0 < p → x.1 = 0) ∧ (1 < p → x.2.1 = 0) ∧ (2 < p → x.2.2 = 0) :=
  Iff.rfl

theorem twoCell_mem (n : ℤ) : ((0, 0, n) : ℤ × ℤ × ℤ) ∈ skeleta 2 := by
  simp [mem_skeleta]

theorem projectivePlane_twoCell_mem (n : ℤ) (q : ℤ) :
    projectivePlane ((0, 0, n) : ℤ × ℤ × ℤ) ∈ skeleta q := by
  simp [projectivePlane_apply, mem_skeleta]

/-- On the first page the class of the `2`-cell has infinite order: the term is the group of
cellular cochains of degree `2`. -/
theorem pageClass_twoCell_one_eq_zero_iff (n : ℤ) :
    pageClass projectivePlane projectivePlane skeleta skeleta skeleta 1 2 (0, 0, n) (twoCell_mem n)
      (projectivePlane_twoCell_mem n _) = 0 ↔ n = 0 := by
  rw [pageClass_eq_zero_iff, mem_boundaries]
  constructor
  · rintro ⟨u, b, hu, -, hb, -, h⟩
    have h1 := hu.2.2 (by norm_num)
    have h2 := hb.2.1 (by norm_num)
    have h3 := congrArg (fun y : ℤ × ℤ × ℤ => y.2.2) h
    simpa [projectivePlane_apply, h1, h2] using h3
  · rintro rfl
    exact ⟨0, 0, zero_mem _, by simp, zero_mem _, by simp, by simp⟩

/-- On every later page the class of the `2`-cell has order two, as in the cohomology
`H²(ℝP²; ℤ) = ℤ/2`. -/
theorem pageClass_twoCell_eq_zero_iff (r : ℤ) (hr : 2 ≤ r) (n : ℤ) :
    pageClass projectivePlane projectivePlane skeleta skeleta skeleta r 2 (0, 0, n) (twoCell_mem n)
      (projectivePlane_twoCell_mem n _) = 0 ↔ Even n := by
  rw [pageClass_eq_zero_iff, mem_boundaries]
  constructor
  · rintro ⟨u, b, hu, -, -, -, h⟩
    have h1 := hu.2.2 (by norm_num)
    have h3 := congrArg (fun y : ℤ × ℤ × ℤ => y.2.2) h
    exact ⟨b.2.1, by simpa [projectivePlane_apply, h1, two_mul] using h3⟩
  · rintro ⟨m, rfl⟩
    refine ⟨0, (0, m, 0), zero_mem _, by simp, ?_, ?_, ?_⟩
    · exact ⟨fun _ => rfl, fun h => absurd h (by omega), fun _ => rfl⟩
    · exact ⟨fun _ => rfl, fun _ => rfl, fun h => absurd h (by norm_num)⟩
    · simp [projectivePlane_apply, two_mul]

/-- The first differential sends the class of the `1`-cell to twice the class of the `2`-cell. -/
theorem pageDifferential_oneCell :
    pageDifferential projectivePlane projectivePlane projectivePlane skeleta skeleta skeleta skeleta
        projectivePlane_comp projectivePlane_comp 1 1
        (pageClass projectivePlane projectivePlane skeleta skeleta skeleta 1 1 (0, 1, 0)
          (by simp [mem_skeleta]) (by simp [mem_skeleta, projectivePlane_apply])) =
      (2 : ℤ) • pageClass projectivePlane projectivePlane skeleta skeleta skeleta 1 (1 + 1)
        (0, 0, 1) (by simp [mem_skeleta]) (projectivePlane_twoCell_mem 1 _) :=
  rfl

end StandardForms.BatsonSeed.Sanity
