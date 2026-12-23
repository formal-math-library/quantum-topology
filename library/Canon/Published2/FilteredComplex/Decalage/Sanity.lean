import Canon.Homology.FilteredComplex
import Canon.Published2.FilteredComplex.Decalage

/-!
# Tests for Deligne's shifted filtration

The shifted filtration is a filtration of the complex, and from the first page on its spectral
sequence is that of the given filtration, one page later. For the filtration with one jump it is the
canonical filtration by truncations.
-/

namespace Published2.FilteredComplex.DecalageTests

open _root_.FilteredComplex

universe u v

section Decalage

variable {R : Type*} [Ring R] {A B C D : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  {dA : A →ₗ[R] B} {dB : B →ₗ[R] C} {dC : C →ₗ[R] D}
  {FA : ℤ → Submodule R A} {FB : ℤ → Submodule R B} {FC : ℤ → Submodule R C}
  {FD : ℤ → Submodule R D}

/-- The cycles up to filtration `r` of the shifted filtration are those of the given one up to
`r + 1`. -/
theorem cycles_decalage (h : dC ∘ₗ dB = 0) (hC : Antitone FC) {n m r p q : ℤ} (hm : m = n + 1)
    (hr : 0 ≤ r) (hq : q = p + n) :
    cycles dB (decalage dB FB FC n) (decalage dC FC FD m) r p = cycles dB FB FC (r + 1) q := by
  subst hm hq
  ext x
  have h₀ : dC (dB x) = 0 := LinearMap.congr_fun h x
  have e : p + n + (r + 1) = p + r + (n + 1) := by ring
  simp only [cycles, decalage, Submodule.mem_inf, Submodule.mem_comap, h₀,
    Submodule.zero_mem, and_true, e, and_assoc, and_congr_right_iff, and_iff_right_iff_imp]
  exact fun _ hx => hC (by omega) hx

/-- The elements that are divided out in the terms are the same. -/
theorem boundaries_decalage (h : dB ∘ₗ dA = 0) (h' : dC ∘ₗ dB = 0) (hB : Antitone FB)
    (hC : Antitone FC) (n p : ℤ) {r : ℤ} (hr : 1 ≤ r) :
    boundaries dA dB (decalage dA FA FB n) (decalage dB FB FC (n + 1)) (decalage dC FC FD (n + 2))
        r p =
      boundaries dA dB FA FB FC (r + 1) (p + (n + 1)) := by
  rw [boundaries, boundaries,
    cycles_decalage h' hC (by ring) (by omega) (show p + (n + 1) + 1 = p + 1 + (n + 1) by ring),
    cycles_decalage h hB (by ring) (by omega)
      (show p + (n + 1) - (r + 1) + 1 = p - r + 1 + n by ring),
    sub_add_cancel, add_sub_cancel_right]

/-- **The shifted filtration has the same spectral sequence.** From the first page on its term
`E_r^p` in degree `n + 1` is the term `E_(r+1)^(p+n+1)` of the given filtration, the classes of one
element corresponding. -/
theorem exists_page_decalage (h : dB ∘ₗ dA = 0) (h' : dC ∘ₗ dB = 0) (hB : Antitone FB)
    (hC : Antitone FC) (n p : ℤ) {r : ℤ} (hr : 1 ≤ r) :
    ∃ e : page dA dB (decalage dA FA FB n) (decalage dB FB FC (n + 1)) (decalage dC FC FD (n + 2))
        r p ≃ₗ[R] page dA dB FA FB FC (r + 1) (p + (n + 1)),
      ∀ (x : cycles dB (decalage dB FB FC (n + 1)) (decalage dC FC FD (n + 2)) r p)
        (y : cycles dB FB FC (r + 1) (p + (n + 1))), (x : B) = y →
          e (Submodule.Quotient.mk x) = Submodule.Quotient.mk y := by
  have hz : cycles dB (decalage dB FB FC (n + 1)) (decalage dC FC FD (n + 2)) r p =
      cycles dB FB FC (r + 1) (p + (n + 1)) :=
    cycles_decalage h' hC (by ring) (by omega) rfl
  refine ⟨Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hz) ?_, fun x y hxy => ?_⟩
  · rw [boundaries_decalage h h' hB hC n p hr]
    ext y
    refine ⟨?_, fun hy => ⟨⟨y.1, hz.ge y.2⟩, hy, rfl⟩⟩
    rintro ⟨x, hx, rfl⟩
    exact hx
  · exact congrArg Submodule.Quotient.mk (Subtype.ext hxy)

/-- For the filtration with `F^0 = K` and `F^1 = 0` the shifted filtration is the canonical one: its
step `p` is the whole complex in degrees below `-p`, the kernel of the differential in degree `-p`,
and zero in the degrees above. -/
theorem decalage_trivial (d : A →ₗ[R] B) (n p : ℤ) :
    decalage d (fun q => if q ≤ 0 then ⊤ else ⊥) (fun q => if q ≤ 0 then ⊤ else ⊥) n p =
      if n < -p then ⊤ else if n = -p then LinearMap.ker d else ⊥ := by
  rw [decalage]
  split_ifs <;> first | omega | simp

end Decalage

/-- The shifted filtration is a filtration by subcomplexes: a cochain complex with a filtration
gives the same complex with the shifted filtration. -/
noncomputable abbrev shifted {R : Type u} [Ring R] (K : OfModules.{u, v} R (ComplexShape.up ℤ)) :
    OfModules.{u, v} R (ComplexShape.up ℤ) where
  __ := K
  piece n p := decalage K.differential (K.piece n) (K.piece (n + 1)) n p
  antitone n p q h := inf_le_inf (K.antitone n (by omega))
    (Submodule.comap_mono (K.antitone (n + 1) (by omega)))
  piece_le_component n p := inf_le_left.trans (K.piece_le_component n _)
  piece_le_comap n m p h := by
    obtain rfl : n + 1 = m := h
    intro x hx
    have h₀ : K.differential (K.differential x) = 0 :=
      LinearMap.congr_fun K.differential_comp_self x
    exact ⟨by rw [← add_assoc]; exact hx.2, by
      change K.differential (K.differential x) ∈ K.piece (n + 1 + 1) (p + (n + 1) + 1)
      rw [h₀]
      exact Submodule.zero_mem _⟩

end Published2.FilteredComplex.DecalageTests
