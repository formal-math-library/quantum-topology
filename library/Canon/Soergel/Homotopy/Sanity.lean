import Mathlib.Algebra.MvPolynomial.Division
import Canon.Soergel.Homotopy
import Canon.Lemmas.Supplements.Soergel.DiagonalResolution
import Canon.Lemmas.Soergel.Basic
import Canon.Lemmas.Soergel.CochainComplex
import Canon.Lemmas.Soergel.Invariance

/-!
# Tests for homotopy equivalence of complexes of graded bimodules

* Homotopy equivalence is an equivalence relation, contains isomorphism, is compatible with the
  grading shifts and induces mutually inverse isomorphisms on homology.
* The complex `R → R` given by the identity is homotopy equivalent to the zero complex, but not
  to `R`; and `R` is not homotopy equivalent to its shift into another homological degree.
* The exact complex `R → R → k` in one variable is not homotopy equivalent to the zero complex:
  homotopy equivalence is finer than an isomorphism on homology, because the homotopies are
  homomorphisms of bimodules.
* The exact complex of bimodules `R ⊗ R → R ⊗ R → R` in one variable is not homotopy equivalent to
  the zero complex, although it is contractible as a complex of left modules: the homotopies
  commute with the right action too.
* `R` is not homotopy equivalent to the bimodule `R` on two strands whose right action is
  permuted: the maps of a homotopy equivalence commute with both actions.
* The Rouquier complexes of the crossings of neighbouring strands satisfy the braid relation.
* In every internal degree a homotopy equivalence gives a homotopy equivalence of cochain
  complexes in the sense of Mathlib.
-/

namespace Soergel

namespace HomotopyTests

open BimoduleComplex

/-- The identity is a homomorphism of bimodules of degree zero. -/
theorem isHom_id {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n) :
    M.IsHom M 0 LinearMap.id :=
  ⟨fun _ => rfl, fun _ => rfl, fun a b m hm => by rwa [add_zero]⟩

/-- The zero map is a homomorphism of bimodules of every degree. -/
theorem isHom_zero {k : Type} [CommRing k] {n : ℕ} (M N : BimoduleComplex k n) (q : ℤ) :
    M.IsHom N q 0 :=
  ⟨fun _ => by simp, fun _ => by simp, fun a b m _ => by simp⟩

/-- Homomorphisms of bimodules compose, and their degrees add. -/
theorem isHom_comp {k : Type} [CommRing k] {n : ℕ} {M N P : BimoduleComplex k n} {q q' : ℤ}
    {f : M.carrier →ₗ[k] N.carrier} {g : N.carrier →ₗ[k] P.carrier}
    (hg : N.IsHom P q' g) (hf : M.IsHom N q f) : M.IsHom P (q + q') (g ∘ₗ f) := by
  refine ⟨fun i => ?_, fun i => ?_, fun a b m hm => ?_⟩
  · rw [LinearMap.comp_assoc, hf.1 i, ← LinearMap.comp_assoc, hg.1 i, LinearMap.comp_assoc]
  · rw [LinearMap.comp_assoc, hf.2.1 i, ← LinearMap.comp_assoc, hg.2.1 i, LinearMap.comp_assoc]
  · have h := hg.2.2 a (b + q) (f m) (hf.2.2 a b m hm)
    rwa [add_assoc] at h

/-- Homomorphisms of bimodules of the same degree add. -/
theorem isHom_add {k : Type} [CommRing k] {n : ℕ} {M N : BimoduleComplex k n} {q : ℤ}
    {f g : M.carrier →ₗ[k] N.carrier} (hf : M.IsHom N q f) (hg : M.IsHom N q g) :
    M.IsHom N q (f + g) := by
  refine ⟨fun i => ?_, fun i => ?_, fun a b m hm => ?_⟩
  · rw [LinearMap.add_comp, LinearMap.comp_add, hf.1 i, hg.1 i]
  · rw [LinearMap.add_comp, LinearMap.comp_add, hf.2.1 i, hg.2.1 i]
  · exact add_mem (hf.2.2 a b m hm) (hg.2.2 a b m hm)

/-- The negative of a homomorphism of bimodules is one. -/
theorem isHom_neg {k : Type} [CommRing k] {n : ℕ} {M N : BimoduleComplex k n} {q : ℤ}
    {f : M.carrier →ₗ[k] N.carrier} (hf : M.IsHom N q f) : M.IsHom N q (-f) := by
  refine ⟨fun i => ?_, fun i => ?_, fun a b m hm => ?_⟩
  · rw [LinearMap.neg_comp, LinearMap.comp_neg, hf.1 i]
  · rw [LinearMap.neg_comp, LinearMap.comp_neg, hf.2.1 i]
  · exact neg_mem (hf.2.2 a b m hm)

/-- Every complex is homotopy equivalent to itself. -/
theorem homotopyEquivalent_refl {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n) :
    M.HomotopyEquivalent M :=
  ⟨LinearMap.id, LinearMap.id, 0, 0, isHom_id M, rfl, isHom_id M, rfl, isHom_zero M M (-1),
    isHom_zero M M (-1), by simp, by simp⟩

/-- Homotopy equivalence is symmetric. -/
theorem homotopyEquivalent_symm {k : Type} [CommRing k] {n : ℕ} {M N : BimoduleComplex k n}
    (e : M.HomotopyEquivalent N) : N.HomotopyEquivalent M := by
  obtain ⟨f, g, h, h', hf, hfd, hg, hgd, hh, hh', e1, e2⟩ := e
  exact ⟨g, f, h', h, hg, hgd, hf, hfd, hh', hh, e2, e1⟩

/-- Homotopy equivalence is transitive. -/
theorem homotopyEquivalent_trans {k : Type} [CommRing k] {n : ℕ} {M N P : BimoduleComplex k n}
    (e₁ : M.HomotopyEquivalent N) (e₂ : N.HomotopyEquivalent P) : M.HomotopyEquivalent P := by
  obtain ⟨f₁, g₁, h₁, h₁', hf₁, hfd₁, hg₁, hgd₁, hh₁, hh₁', e11, e12⟩ := e₁
  obtain ⟨f₂, g₂, h₂, h₂', hf₂, hfd₂, hg₂, hgd₂, hh₂, hh₂', e21, e22⟩ := e₂
  refine ⟨f₂ ∘ₗ f₁, g₁ ∘ₗ g₂, h₁ + g₁ ∘ₗ h₂ ∘ₗ f₁, h₂' + f₂ ∘ₗ h₁' ∘ₗ g₂, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · have h := isHom_comp hf₂ hf₁
    rwa [add_zero] at h
  · rw [LinearMap.comp_assoc, hfd₁, ← LinearMap.comp_assoc, hfd₂, LinearMap.comp_assoc]
  · have h := isHom_comp hg₁ hg₂
    rwa [add_zero] at h
  · rw [LinearMap.comp_assoc, hgd₂, ← LinearMap.comp_assoc, hgd₁, LinearMap.comp_assoc]
  · refine isHom_add hh₁ ?_
    have h := isHom_comp hg₁ (isHom_comp hh₂ hf₁)
    rwa [zero_add, add_zero] at h
  · refine isHom_add hh₂' ?_
    have h := isHom_comp hf₂ (isHom_comp hh₁' hg₂)
    rwa [zero_add, add_zero] at h
  · refine LinearMap.ext fun m => ?_
    have a1 := LinearMap.congr_fun e11 m
    have a2 := LinearMap.congr_fun e21 (f₁ m)
    have c1 := LinearMap.congr_fun hfd₁ m
    have c2 := LinearMap.congr_fun hgd₁ (h₂ (f₁ m))
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.id_coe, id_eq] at a1 a2 c1 c2 ⊢
    have a3 := congrArg g₁ a2
    rw [map_sub, map_add] at a3
    have e : g₁ (g₂ (f₂ (f₁ m))) - m =
        (g₁ (g₂ (f₂ (f₁ m))) - g₁ (f₁ m)) + (g₁ (f₁ m) - m) := by abel
    rw [e, a3, a1, map_add, c1, ← c2]
    abel
  · refine LinearMap.ext fun m => ?_
    have a1 := LinearMap.congr_fun e22 m
    have a2 := LinearMap.congr_fun e12 (g₂ m)
    have c1 := LinearMap.congr_fun hgd₂ m
    have c2 := LinearMap.congr_fun hfd₂ (h₁' (g₂ m))
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.id_coe, id_eq] at a1 a2 c1 c2 ⊢
    have a3 := congrArg f₂ a2
    rw [map_sub, map_add] at a3
    have e : f₂ (f₁ (g₁ (g₂ m))) - m =
        (f₂ (f₁ (g₁ (g₂ m))) - f₂ (g₂ m)) + (f₂ (g₂ m) - m) := by abel
    rw [e, a3, a1, map_add, c1, ← c2]
    abel

/-- Isomorphic complexes are homotopy equivalent: mutually inverse chain maps that are
homomorphisms of bimodules form a homotopy equivalence with zero homotopies. -/
theorem homotopyEquivalent_of_inverse {k : Type} [CommRing k] {n : ℕ} {M N : BimoduleComplex k n}
    (f : M.carrier →ₗ[k] N.carrier) (g : N.carrier →ₗ[k] M.carrier) (hf : M.IsHom N 0 f)
    (hfd : f ∘ₗ M.d = N.d ∘ₗ f) (hg : N.IsHom M 0 g) (hgd : g ∘ₗ N.d = M.d ∘ₗ g)
    (hgf : g ∘ₗ f = LinearMap.id) (hfg : f ∘ₗ g = LinearMap.id) : M.HomotopyEquivalent N :=
  ⟨f, g, 0, 0, hf, hfd, hg, hgd, isHom_zero M M (-1), isHom_zero N N (-1), by simp [hgf],
    by simp [hfg]⟩

/-- A homotopy equivalence induces mutually inverse isomorphisms on homology: there are chain maps
`f` and `g` such that `g (f x) - x` is a boundary for every cycle `x` of `M`, and `f (g y) - y` is
a boundary for every cycle `y` of `N`. -/
theorem homotopyEquivalent_homology {k : Type} [CommRing k] {n : ℕ} {M N : BimoduleComplex k n}
    (e : M.HomotopyEquivalent N) :
    ∃ (f : M.carrier →ₗ[k] N.carrier) (g : N.carrier →ₗ[k] M.carrier),
      f ∘ₗ M.d = N.d ∘ₗ f ∧ g ∘ₗ N.d = M.d ∘ₗ g ∧
      (∀ x, M.d x = 0 → ∃ w, M.d w = g (f x) - x) ∧
      ∀ y, N.d y = 0 → ∃ z, N.d z = f (g y) - y := by
  obtain ⟨f, g, h, h', hf, hfd, hg, hgd, hh, hh', e1, e2⟩ := e
  refine ⟨f, g, hfd, hgd, fun x hx => ⟨h x, ?_⟩, fun y hy => ⟨h' y, ?_⟩⟩
  · have a1 := LinearMap.congr_fun e1 x
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.id_coe, id_eq] at a1
    rw [a1, hx, map_zero, add_zero]
  · have a2 := LinearMap.congr_fun e2 y
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.id_coe, id_eq] at a2
    rw [a2, hy, map_zero, add_zero]

/-- A homomorphism of bimodules is one between the shifted complexes. -/
theorem isHom_shift {k : Type} [CommRing k] {n : ℕ} {M N : BimoduleComplex k n} {q : ℤ}
    {f : M.carrier →ₗ[k] N.carrier} (hf : M.IsHom N q f) (a b : ℤ) :
    (M.shift a b).IsHom (N.shift a b) q f := by
  refine ⟨hf.1, hf.2.1, fun a' b' m hm => ?_⟩
  have h := hf.2.2 (a' - a) (b' - b) m hm
  rw [show b' - b + q = b' + q - b by ring] at h
  exact h

/-- A scalar multiple of a homomorphism of bimodules is one. -/
theorem isHom_smul {k : Type} [CommRing k] {n : ℕ} {M N : BimoduleComplex k n} {q : ℤ}
    {f : M.carrier →ₗ[k] N.carrier} (hf : M.IsHom N q f) (c : k) : M.IsHom N q (c • f) := by
  refine ⟨fun i => ?_, fun i => ?_, fun a b m hm => ?_⟩
  · rw [LinearMap.smul_comp, LinearMap.comp_smul, hf.1 i]
  · rw [LinearMap.smul_comp, LinearMap.comp_smul, hf.2.1 i]
  · exact Submodule.smul_mem _ c (hf.2.2 a b m hm)

/-- Homotopy equivalence is compatible with the grading shifts. -/
theorem homotopyEquivalent_shift {k : Type} [CommRing k] {n : ℕ} {M N : BimoduleComplex k n}
    (e : M.HomotopyEquivalent N) (a b : ℤ) : (M.shift a b).HomotopyEquivalent (N.shift a b) := by
  obtain ⟨f, g, h, h', hf, hfd, hg, hgd, hh, hh', e1, e2⟩ := e
  have hε : ((b.negOnePow : ℤ) : k) * ((b.negOnePow : ℤ) : k) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add,
      Int.negOnePow_even _ (Even.add_self b), Units.val_one, Int.cast_one]
  have key : ∀ {V : Type} [AddCommGroup V] [Module k V] (d h : V →ₗ[k] V),
      (((b.negOnePow : ℤ) : k) • d) ∘ₗ (((b.negOnePow : ℤ) : k) • h) +
        (((b.negOnePow : ℤ) : k) • h) ∘ₗ (((b.negOnePow : ℤ) : k) • d) = d ∘ₗ h + h ∘ₗ d := by
    intro V _ _ d h
    rw [LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.smul_comp,
      smul_smul, smul_smul, hε, one_smul, one_smul]
  have key' : ∀ {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
      (f : V →ₗ[k] W) (d : V →ₗ[k] V) (d' : W →ₗ[k] W), f ∘ₗ d = d' ∘ₗ f →
      f ∘ₗ (((b.negOnePow : ℤ) : k) • d) = (((b.negOnePow : ℤ) : k) • d') ∘ₗ f := by
    intro V W _ _ _ _ f d d' hfd
    rw [LinearMap.comp_smul, LinearMap.smul_comp, hfd]
  exact ⟨f, g, ((b.negOnePow : ℤ) : k) • h, ((b.negOnePow : ℤ) : k) • h', isHom_shift hf a b,
    key' f M.d N.d hfd, isHom_shift hg a b, key' g N.d M.d hgd, isHom_shift (isHom_smul hh _) a b,
    isHom_shift (isHom_smul hh' _) a b, e1.trans (key M.d h).symm, e2.trans (key N.d h').symm⟩

/-- The zero complex of bimodules. -/
def zeroComplex (k : Type) [CommRing k] (n : ℕ) : BimoduleComplex k n where
  carrier := PUnit
  xl _ := 0
  xr _ := 0
  xl_comm _ _ := rfl
  xr_comm _ _ := rfl
  xl_xr_comm _ _ := rfl
  piece _ _ := ⊥
  isInternal := by
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ (Subsingleton.elim _ _)
    intro p
    simp
  xl_mem _ _ _ _ _ := Subsingleton.elim _ _
  xr_mem _ _ _ _ _ := Subsingleton.elim _ _
  d := 0
  d_xl _ := rfl
  d_xr _ := rfl
  d_mem _ _ _ _ := Subsingleton.elim _ _
  d_comp_d := rfl

/-- The complex `R → R` given by the identity is contractible: it is homotopy equivalent to the
zero complex, through the zero maps and the homotopy `(x, y) ↦ -(y, 0)`. -/
theorem homotopyEquivalent_identityCone_zeroComplex (k : Type) [CommRing k] (n : ℕ) :
    (identityCone k n).HomotopyEquivalent (zeroComplex k n) := by
  refine ⟨0, 0, -identityConeHomotopy k n, 0, isHom_zero _ _ 0, ?_, isHom_zero _ _ 0, ?_,
    isHom_neg (isHom_identityConeHomotopy k n), isHom_zero _ _ (-1), ?_, ?_⟩
  · rw [LinearMap.zero_comp, LinearMap.comp_zero]
  · rw [LinearMap.zero_comp, LinearMap.comp_zero]
  · rw [LinearMap.comp_zero, zero_sub, LinearMap.comp_neg, LinearMap.neg_comp, ← neg_add,
      identityCone_d_comp_homotopy]
  · exact LinearMap.ext fun m => Subsingleton.elim (α := PUnit) _ _

/-- The complex `R → R` given by the identity is not homotopy equivalent to `R`. -/
theorem not_homotopyEquivalent_identityCone_regular (k : Type) [CommRing k] [Nontrivial k]
    (n : ℕ) : ¬ (identityCone k n).HomotopyEquivalent (regular k n) := by
  rintro ⟨f, g, h, h', hf, hfd, hg, hgd, hh, hh', e1, e2⟩
  have hd : (regular k n).d = 0 := rfl
  rw [hd, LinearMap.zero_comp, LinearMap.comp_zero, add_zero, sub_eq_zero] at e2
  have h1 : f (g (1 : MvPolynomial (Fin n) k)) = (1 : MvPolynomial (Fin n) k) :=
    LinearMap.congr_fun e2 (1 : MvPolynomial (Fin n) k)
  have hmem : (1 : MvPolynomial (Fin n) k) ∈ (regular k n).piece 0 0 := by
    change (1 : MvPolynomial (Fin n) k) ∈ (if (0 : ℤ) = 0 then polyPiece k n 0 else ⊥)
    rw [if_pos rfl]
    exact one_mem_polyPiece k n
  have hg1 := (mem_identityCone_piece k n 0 (0 + 0) (g (1 : MvPolynomial (Fin n) k))).mp
    (hg.2.2 0 0 (1 : MvPolynomial (Fin n) k) hmem)
  have hfst : (g (1 : MvPolynomial (Fin n) k)).1 = 0 := by
    have := hg1.1
    rwa [if_neg (by norm_num), Submodule.mem_bot] at this
  have hd2 : (identityCone k n).d ((g (1 : MvPolynomial (Fin n) k)).2, 0) =
      g (1 : MvPolynomial (Fin n) k) := by
    rw [identityCone_d_apply]
    exact Prod.ext hfst.symm rfl
  have h2 : f (g (1 : MvPolynomial (Fin n) k)) = 0 := by
    rw [← hd2]
    exact LinearMap.congr_fun hfd ((g (1 : MvPolynomial (Fin n) k)).2, 0)
  rw [h2] at h1
  exact (zero_ne_one (α := MvPolynomial (Fin n) k)) h1

/-- The same over the rational numbers, on one strand. -/
theorem not_homotopyEquivalent_identityCone_regular_rat :
    ¬ (identityCone ℚ 1).HomotopyEquivalent (regular ℚ 1) :=
  not_homotopyEquivalent_identityCone_regular ℚ 1

/-- The bimodule `R` is not homotopy equivalent to its shift into homological degree one: the
maps of a homotopy equivalence preserve the homological degree. -/
theorem not_homotopyEquivalent_regular_shift (k : Type) [CommRing k] [Nontrivial k] (n : ℕ) :
    ¬ (regular k n).HomotopyEquivalent ((regular k n).shift 0 1) := by
  rintro ⟨f, g, h, h', hf, hfd, hg, hgd, hh, hh', e1, e2⟩
  have hd : (regular k n).d = 0 := rfl
  rw [hd, LinearMap.zero_comp, LinearMap.comp_zero, add_zero, sub_eq_zero] at e1
  have h1 : g (f (1 : MvPolynomial (Fin n) k)) = (1 : MvPolynomial (Fin n) k) :=
    LinearMap.congr_fun e1 (1 : MvPolynomial (Fin n) k)
  have hmem : (1 : MvPolynomial (Fin n) k) ∈ (regular k n).piece 0 0 := by
    change (1 : MvPolynomial (Fin n) k) ∈ (if (0 : ℤ) = 0 then polyPiece k n 0 else ⊥)
    rw [if_pos rfl]
    exact one_mem_polyPiece k n
  have hf1 : f (1 : MvPolynomial (Fin n) k) ∈ ((regular k n).shift 0 1).piece 0 (0 + 0) :=
    hf.2.2 0 0 (1 : MvPolynomial (Fin n) k) hmem
  have hf0 : f (1 : MvPolynomial (Fin n) k) = 0 := by
    have hf2 : (f (1 : MvPolynomial (Fin n) k) : MvPolynomial (Fin n) k) ∈
        (if (0 : ℤ) + 0 - 1 = 0 then polyPiece k n (0 - 0) else ⊥ :
          Submodule k (MvPolynomial (Fin n) k)) := hf1
    rw [if_neg (by norm_num)] at hf2
    exact (Submodule.mem_bot k).mp hf2
  rw [hf0, map_zero] at h1
  exact (zero_ne_one (α := MvPolynomial (Fin n) k)) h1

/-- Acyclicity passes along a homotopy equivalence: if every cycle of `N` is a boundary, then so
is every cycle of `M`. -/
theorem homotopyEquivalent_acyclic {k : Type} [CommRing k] {n : ℕ} {M N : BimoduleComplex k n}
    (e : M.HomotopyEquivalent N) (hN : ∀ y, N.d y = 0 → ∃ z, N.d z = y) (x : M.carrier)
    (hx : M.d x = 0) : ∃ w, M.d w = x := by
  obtain ⟨f, g, h, h', hf, hfd, hg, hgd, hh, hh', e1, e2⟩ := e
  have c1 := LinearMap.congr_fun hfd x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hx, map_zero] at c1
  obtain ⟨z, hz⟩ := hN (f x) c1.symm
  have a1 := LinearMap.congr_fun e1 x
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.id_coe, id_eq] at a1
  rw [hx, map_zero, add_zero, ← hz] at a1
  have c2 := LinearMap.congr_fun hgd z
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at c2
  refine ⟨g z - h x, ?_⟩
  rw [map_sub, ← c2, ← a1]
  abel

/-- The complex `R → R` given by the identity is acyclic, as the zero complex is. -/
theorem identityCone_acyclic (k : Type) [CommRing k] (n : ℕ) (x : (identityCone k n).carrier)
    (hx : (identityCone k n).d x = 0) : ∃ w, (identityCone k n).d w = x :=
  homotopyEquivalent_acyclic (homotopyEquivalent_identityCone_zeroComplex k n)
    (fun y _ => ⟨y, Subsingleton.elim (α := PUnit) _ _⟩) x hx

/-- Evaluation of a polynomial in one variable at zero, with values in the polynomials in no
variables. -/
noncomputable def evalZero (k : Type) [CommRing k] :
    MvPolynomial (Fin 1) k →ₗ[k] MvPolynomial (Fin 0) k :=
  (MvPolynomial.aeval (fun _ : Fin 1 => (0 : MvPolynomial (Fin 0) k))).toLinearMap

/-- Evaluation at zero kills the multiples of the variable. -/
theorem evalZero_X_mul (k : Type) [CommRing k] (i : Fin 1) (p : MvPolynomial (Fin 1) k) :
    evalZero k (MvPolynomial.X i * p) = 0 := by
  simp [evalZero]

/-- Evaluation at zero fixes the constants. -/
theorem evalZero_C (k : Type) [CommRing k] (c : k) :
    evalZero k (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [evalZero]

/-- Evaluation at zero is the constant coefficient. -/
theorem evalZero_eq (k : Type) [CommRing k] (p : MvPolynomial (Fin 1) k) :
    evalZero k p = MvPolynomial.C (MvPolynomial.coeff 0 p) := by
  simp [evalZero, MvPolynomial.constantCoeff_eq]

/-- Evaluation at zero preserves the degree. -/
theorem evalZero_mem (k : Type) [CommRing k] (a : ℤ) (p : MvPolynomial (Fin 1) k)
    (hp : p ∈ polyPiece k 1 a) : evalZero k p ∈ polyPiece k 0 a := by
  rw [evalZero_eq]
  by_cases hc : MvPolynomial.coeff 0 p = 0
  · rw [hc, map_zero]
    exact zero_mem _
  · have := (mem_polyPiece_iff k 1).mp hp 0 hc
    rw [← this]
    simpa using C_mem_polyPiece k 0 (MvPolynomial.coeff 0 p)

/-- The complex `R → R → k` in one variable `x`, in homological degrees `-2`, `-1`, `0`:
multiplication by `x` followed by evaluation at zero, so that `(p, q, c)` has differential
`(0, x p, q(0))`. The variable acts by zero on `k`. -/
noncomputable def augmentedKoszul (k : Type) [CommRing k] : BimoduleComplex k 1 where
  carrier := MvPolynomial (Fin 1) k × MvPolynomial (Fin 1) k × MvPolynomial (Fin 0) k
  xl i := (LinearMap.mulLeft k (MvPolynomial.X i)).prodMap
    ((LinearMap.mulLeft k (MvPolynomial.X i)).prodMap 0)
  xr i := (LinearMap.mulLeft k (MvPolynomial.X i)).prodMap
    ((LinearMap.mulLeft k (MvPolynomial.X i)).prodMap 0)
  xl_comm i j := by
    refine LinearMap.ext fun m => ?_
    exact Prod.ext (mul_left_comm _ _ _) (Prod.ext (mul_left_comm _ _ _) rfl)
  xr_comm i j := by
    refine LinearMap.ext fun m => ?_
    exact Prod.ext (mul_left_comm _ _ _) (Prod.ext (mul_left_comm _ _ _) rfl)
  xl_xr_comm i j := by
    refine LinearMap.ext fun m => ?_
    exact Prod.ext (mul_left_comm _ _ _) (Prod.ext (mul_left_comm _ _ _) rfl)
  piece a b := (if b = -2 then polyPiece k 1 (a - 2) else ⊥).prod
    ((if b = -1 then polyPiece k 1 a else ⊥).prod (if b = 0 then polyPiece k 0 a else ⊥))
  isInternal := Internal.isInternal_prod
    (fun p : ℤ × ℤ => if p.2 = -2 then polyPiece k 1 (p.1 - 2) else ⊥)
    (fun p : ℤ × ℤ => (if p.2 = -1 then polyPiece k 1 p.1 else ⊥).prod
      (if p.2 = 0 then polyPiece k 0 p.1 else ⊥))
    (Internal.isInternal_comp_equiv (fun p : ℤ × ℤ => if p.2 = -2 then polyPiece k 1 p.1 else ⊥)
      (Internal.isInternal_slice (polyPiece k 1) (isInternal_polyPiece k 1) (-2))
      ⟨fun p => (p.1 - 2, p.2), fun p => (p.1 + 2, p.2), fun p => by simp, fun p => by simp⟩)
    (Internal.isInternal_prod
      (fun p : ℤ × ℤ => if p.2 = -1 then polyPiece k 1 p.1 else ⊥)
      (fun p : ℤ × ℤ => if p.2 = 0 then polyPiece k 0 p.1 else ⊥)
      (Internal.isInternal_slice (polyPiece k 1) (isInternal_polyPiece k 1) (-1))
      (Internal.isInternal_slice (polyPiece k 0) (isInternal_polyPiece k 0) 0))
  xl_mem i a b m hm := by
    rw [Submodule.mem_prod, Submodule.mem_prod] at hm ⊢
    obtain ⟨h1, h2, h3⟩ := hm
    refine ⟨?_, X_mul_mem_slice k 1 (-1) i a b m.2.1 h2, zero_mem _⟩
    have h := X_mul_mem_slice k 1 (-2) i (a - 2) b m.1 h1
    rwa [show a - 2 + 2 = a + 2 - 2 by ring] at h
  xr_mem i a b m hm := by
    rw [Submodule.mem_prod, Submodule.mem_prod] at hm ⊢
    obtain ⟨h1, h2, h3⟩ := hm
    refine ⟨?_, X_mul_mem_slice k 1 (-1) i a b m.2.1 h2, zero_mem _⟩
    have h := X_mul_mem_slice k 1 (-2) i (a - 2) b m.1 h1
    rwa [show a - 2 + 2 = a + 2 - 2 by ring] at h
  d := LinearMap.prod 0 (LinearMap.prod
    (LinearMap.mulLeft k (MvPolynomial.X 0) ∘ₗ LinearMap.fst k _ _)
    (evalZero k ∘ₗ LinearMap.fst k _ _ ∘ₗ LinearMap.snd k _ _))
  d_xl i := by
    refine LinearMap.ext fun m => ?_
    exact Prod.ext (mul_zero _).symm (Prod.ext (mul_left_comm _ _ _) (evalZero_X_mul k i _))
  d_xr i := by
    refine LinearMap.ext fun m => ?_
    exact Prod.ext (mul_zero _).symm (Prod.ext (mul_left_comm _ _ _) (evalZero_X_mul k i _))
  d_mem a b m hm := by
    rw [Submodule.mem_prod, Submodule.mem_prod] at hm ⊢
    obtain ⟨h1, h2, h3⟩ := hm
    refine ⟨zero_mem _, ?_, ?_⟩
    · by_cases hb : b = -2
      · subst hb
        rw [if_pos rfl] at h1
        have h := X_mul_mem_polyPiece k 1 0 (a - 2) m.1 h1
        rw [sub_add_cancel] at h
        simpa using h
      · rw [if_neg hb, Submodule.mem_bot] at h1
        change MvPolynomial.X 0 * m.1 ∈ _
        rw [h1, mul_zero]
        exact zero_mem _
    · by_cases hb : b = -1
      · subst hb
        rw [if_pos rfl] at h2
        simpa using evalZero_mem k a m.2.1 h2
      · rw [if_neg hb, Submodule.mem_bot] at h2
        change evalZero k m.2.1 ∈ _
        rw [h2, map_zero]
        exact zero_mem _
  d_comp_d := by
    refine LinearMap.ext fun m => ?_
    exact Prod.ext rfl (Prod.ext (mul_zero _) (evalZero_X_mul k 0 _))

/-- The differential of the complex `R → R → k`. -/
theorem augmentedKoszul_d_apply (k : Type) [CommRing k] (p q : MvPolynomial (Fin 1) k)
    (c : MvPolynomial (Fin 0) k) :
    (augmentedKoszul k).d (p, q, c) = (0, MvPolynomial.X 0 * p, evalZero k q) :=
  rfl

/-- The action of the variable on the complex `R → R → k`. -/
theorem augmentedKoszul_xl_apply (k : Type) [CommRing k] (i : Fin 1)
    (p q : MvPolynomial (Fin 1) k) (c : MvPolynomial (Fin 0) k) :
    (augmentedKoszul k).xl i (p, q, c) = (MvPolynomial.X i * p, MvPolynomial.X i * q, 0) :=
  rfl

/-- A polynomial in one variable `x` with `x p = 0` is zero. -/
theorem eq_zero_of_X_mul_eq_zero (k : Type) [CommRing k] (i : Fin 1) (p : MvPolynomial (Fin 1) k)
    (h : MvPolynomial.X i * p = 0) : p = 0 := by
  have h' := MvPolynomial.X_mul_divMonomial i p
  rw [h] at h'
  rw [← h']
  exact MvPolynomial.ext _ _ fun d => by simp

/-- The complex `R → R → k` is exact: every cycle is a boundary. -/
theorem augmentedKoszul_acyclic (k : Type) [CommRing k] (m : (augmentedKoszul k).carrier)
    (hm : (augmentedKoszul k).d m = 0) : ∃ w, (augmentedKoszul k).d w = m := by
  obtain ⟨p, q, c⟩ := m
  rw [augmentedKoszul_d_apply] at hm
  have h1 : MvPolynomial.X 0 * p = 0 := congrArg (fun t => t.2.1) hm
  have h2 : evalZero k q = 0 := congrArg (fun t => t.2.2) hm
  have hp : p = 0 := eq_zero_of_X_mul_eq_zero k 0 p h1
  obtain ⟨c₀, rfl⟩ := MvPolynomial.C_surjective (Fin 0) c
  rw [evalZero_eq, ← MvPolynomial.C_0, (MvPolynomial.C_injective (Fin 0) k).eq_iff] at h2
  have hq : MvPolynomial.X 0 ∣ q := by
    rw [MvPolynomial.X_dvd_iff_modMonomial_eq_zero]
    refine MvPolynomial.ext _ _ fun d => ?_
    by_cases hd : Finsupp.single 0 1 ≤ d
    · rw [MvPolynomial.coeff_modMonomial_of_le _ hd, MvPolynomial.coeff_zero]
    · rw [MvPolynomial.coeff_modMonomial_of_not_le _ hd, MvPolynomial.coeff_zero]
      have hd0 : d = 0 := by
        refine Finsupp.ext fun j => ?_
        rw [Subsingleton.elim j 0]
        by_contra hne
        refine hd (Finsupp.le_def.mpr fun j' => ?_)
        rw [Subsingleton.elim j' 0, Finsupp.single_eq_same]
        exact Nat.one_le_iff_ne_zero.mpr hne
      rw [hd0, h2]
  obtain ⟨q', rfl⟩ := hq
  refine ⟨(q', MvPolynomial.C c₀, 0), ?_⟩
  rw [augmentedKoszul_d_apply, evalZero_C, hp]

/-- In the complex `R → R → k`, an element killed by the variable is a cycle. -/
theorem augmentedKoszul_d_eq_zero_of_xl (k : Type) [CommRing k] (w : (augmentedKoszul k).carrier)
    (hw : (augmentedKoszul k).xl 0 w = 0) : (augmentedKoszul k).d w = 0 := by
  obtain ⟨p, q, c⟩ := w
  rw [augmentedKoszul_xl_apply] at hw
  have hp : p = 0 := eq_zero_of_X_mul_eq_zero k 0 p (congrArg (fun t => t.1) hw)
  have hq : q = 0 := eq_zero_of_X_mul_eq_zero k 0 q (congrArg (fun t => t.2.1) hw)
  rw [augmentedKoszul_d_apply, hp, hq, mul_zero, map_zero]
  rfl

/-- The exact complex `R → R → k` is not homotopy equivalent to the zero complex: a homotopy that
is a homomorphism of bimodules sends `k`, on which the variable acts by zero, to cycles. So
homotopy equivalence is finer than an isomorphism on homology. -/
theorem not_homotopyEquivalent_augmentedKoszul_zeroComplex (k : Type) [CommRing k]
    [Nontrivial k] : ¬ (augmentedKoszul k).HomotopyEquivalent (zeroComplex k 1) := by
  rintro ⟨f, g, h, h', hf, hfd, hg, hgd, hh, hh', e1, e2⟩
  obtain ⟨v, hv, hdv, hxv⟩ : ∃ v : (augmentedKoszul k).carrier,
      v ≠ 0 ∧ (augmentedKoszul k).d v = 0 ∧ (augmentedKoszul k).xl 0 v = 0 := by
    refine ⟨((0, 0, 1) : MvPolynomial (Fin 1) k × MvPolynomial (Fin 1) k ×
      MvPolynomial (Fin 0) k), fun h0 => one_ne_zero (congrArg (fun t => t.2.2) h0), ?_, ?_⟩
    · rw [augmentedKoszul_d_apply, mul_zero, map_zero]
      rfl
    · rw [augmentedKoszul_xl_apply, mul_zero]
      rfl
  have hx : h ((augmentedKoszul k).xl 0 v) = (augmentedKoszul k).xl 0 (h v) :=
    LinearMap.congr_fun (hh.1 0) v
  rw [hxv, map_zero] at hx
  have hdh : (augmentedKoszul k).d (h v) = 0 := augmentedKoszul_d_eq_zero_of_xl k (h v) hx.symm
  have hf0 : f v = 0 := Subsingleton.elim (α := PUnit) _ _
  have a1 : g (f v) - v = (augmentedKoszul k).d (h v) + h ((augmentedKoszul k).d v) :=
    LinearMap.congr_fun e1 v
  rw [hf0, map_zero, hdh, hdv, map_zero, add_zero, zero_sub, neg_eq_zero] at a1
  exact hv a1

/-- The exact complex `R ⊗ R → R ⊗ R → R` is not homotopy equivalent to the zero complex, although
it is contractible as a complex of left modules: homotopies commute with both actions. -/
theorem not_homotopyEquivalent_diagonalResolution_zeroComplex (k : Type) [CommRing k]
    [Nontrivial k] :
    ¬ (Supplements.DiagonalResolution.diagonalResolution k).HomotopyEquivalent
      (zeroComplex k 1) := by
  rintro ⟨f, g, h, h', hf, hfd, hg, hgd, hh, hh', e1, e2⟩
  refine Supplements.DiagonalResolution.contraction_ne k (hh.1 0) (hh.2.1 0) ?_
  have hf0 : f = 0 := LinearMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _
  rw [← e1, hf0, LinearMap.comp_zero, zero_sub]

/-- On two strands `R` is not homotopy equivalent to `R` with its right action twisted by the
transposition, although the two have the same left action and the same pieces. -/
theorem not_homotopyEquivalent_regular_twistedRegular :
    ¬ (regular ℚ 2).HomotopyEquivalent (twistedRegular ℚ 2 (Equiv.swap 0 1)) := by
  rintro ⟨f, g, h, h', hf, hfd, hg, hgd, hh, hh', e1, e2⟩
  have hd : (regular ℚ 2).d = 0 := rfl
  rw [hd, LinearMap.zero_comp, LinearMap.comp_zero, add_zero, sub_eq_zero] at e1
  have h1 : g (f (1 : MvPolynomial (Fin 2) ℚ)) = (1 : MvPolynomial (Fin 2) ℚ) :=
    LinearMap.congr_fun e1 (1 : MvPolynomial (Fin 2) ℚ)
  obtain ⟨F, hF⟩ : ∃ F : MvPolynomial (Fin 2) ℚ →ₗ[ℚ] MvPolynomial (Fin 2) ℚ, F = f :=
    ⟨f, rfl⟩
  have hl : F (MvPolynomial.X 0 * 1) = MvPolynomial.X 0 * F 1 := by
    rw [hF]
    exact LinearMap.congr_fun (hf.1 0) (1 : MvPolynomial (Fin 2) ℚ)
  have hr : F (MvPolynomial.X 0 * 1) =
      MvPolynomial.X (Equiv.swap (0 : Fin 2) 1 0) * F 1 := by
    rw [hF]
    exact LinearMap.congr_fun (hf.2.1 0) (1 : MvPolynomial (Fin 2) ℚ)
  rw [Equiv.swap_apply_left] at hr
  have hf0 : f (1 : MvPolynomial (Fin 2) ℚ) = 0 := by
    have hF0 : F 1 = 0 := by
      by_contra hne
      exact absurd (MvPolynomial.X_injective (mul_right_cancel₀ hne (hl.symm.trans hr)))
        (by decide)
    rw [hF] at hF0
    exact hF0
  rw [hf0, map_zero] at h1
  exact (zero_ne_one (α := MvPolynomial (Fin 2) ℚ)) h1

/-- The example of the sources: the Rouquier complexes `F_i` and `F_j` of the crossings of
neighbouring strands satisfy the braid relation `F_i F_j F_i ≃ F_j F_i F_j`. -/
theorem homotopyEquivalent_braid (k : Type) [CommRing k] (n : ℕ) (i j : Fin (n - 1))
    (hij : i.val + 1 = j.val) :
    (((positiveEH k n i).tensor (positiveEH k n j)).tensor (positiveEH k n i)).HomotopyEquivalent
      (((positiveEH k n j).tensor (positiveEH k n i)).tensor (positiveEH k n j)) :=
  (htpyEquiv_positiveEH_tensor_braid k n i j hij).homotopyEquivalent

/-- Link with Mathlib: a homotopy equivalence of complexes of graded bimodules restricts, in every
internal degree `a`, to a homotopy equivalence (Mathlib's `HomotopyEquiv`) between the cochain
complexes of modules over the ground ring formed by the parts of internal degree `a`. -/
theorem homotopyEquivalent_strand {k : Type} [CommRing k] {n : ℕ} {M N : BimoduleComplex k n}
    (h : M.HomotopyEquivalent N) (a : ℤ) : Nonempty (HomotopyEquiv (M.strand a) (N.strand a)) :=
  h.nonempty_homotopyEquiv_strand a

end HomotopyTests

end Soergel
