/-
The elimination of a single isomorphism from a cochain complex.
-/
import Canon.Published.Homology.EliminationEquiv

/-!
# The elimination of a single isomorphism

Let `K` be a cochain complex in an additive category, with `K.X n ≅ B ⊞ C` and
`K.X (n + 1) ≅ D ⊞ E`, such that the component `B ⟶ D` of the differential is an isomorphism.  This
file builds the Gaussian elimination that cancels this isomorphism and nothing else
(`GaussianElimination.single`), and describes its summands
(`GaussianElimination.exists_summands`).
-/

open CategoryTheory Limits

noncomputable section

namespace Published.Homology.GaussianElimination

universe v u w

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasBinaryBiproducts V]

/-- The reduced differential, for given names of the summands and of the components of the
differential. -/
theorem reducedDifferential_eq {ι : Type w} {c : ComplexShape ι} {K : HomologicalComplex V c}
    (S : GaussianElimination K) {i j : ι} (h : c.Rel i j) {B C D E : V} (s : S.source i ≅ B)
    (a : S.rest i ≅ C) (t : S.target j ≅ D) (b : S.rest j ≅ E) {φ : B ⟶ D} [IsIso φ] {l : C ⟶ D}
    {m : B ⟶ E} {n : C ⟶ E} (hφ : S.phi i j = s.hom ≫ φ ≫ t.inv)
    (hl : S.lam i j = a.hom ≫ l ≫ t.inv) (hm : S.mu i j = s.hom ≫ m ≫ b.inv)
    (hn : S.nu i j = a.hom ≫ n ≫ b.inv) :
    S.reducedDifferential i j = a.hom ≫ (n - l ≫ inv φ ≫ m) ≫ b.inv := by
  have h1 := S.phi_phiInv i
  rw [c.next_eq' h, hφ] at h1
  have h2 : S.phiInv i j = t.hom ≫ inv φ ≫ s.inv := by
    rw [← cancel_epi (s.hom ≫ φ ≫ t.inv), h1]
    simp
  simp [reducedDifferential, zigzag, hl, hm, hn, h2]

/-- If nothing starts in the object `i`, then the reduced differential out of `rest i` is the
component of the differential. -/
theorem reducedDifferential_of_isZero {ι : Type w} {c : ComplexShape ι}
    {L : HomologicalComplex V c} (S : GaussianElimination L) {i : ι} (h : IsZero (S.source i)) (j : ι) :
    S.reducedDifferential i j = S.inclRest i ≫ L.d i j ≫ S.projRest j := by
  have h1 : S.phiInv i j = 0 := h.eq_of_tgt _ _
  simp [reducedDifferential, zigzag, h1, S.nu_eq]

/-- A splitting of an object into three summands. -/
structure Piece (X : V) where
  /-- The first summand. -/
  source : V
  /-- The second summand. -/
  target : V
  /-- The third summand. -/
  rest : V
  /-- The splitting. -/
  split : X ≅ source ⊞ target ⊞ rest

namespace Piece

variable {X : V} (P : Piece X)

/-- The inclusion of the first summand. -/
def inclSource : P.source ⟶ X := biprod.inl ≫ P.split.inv

/-- The inclusion of the third summand. -/
def inclRest : P.rest ⟶ X := biprod.inr ≫ biprod.inr ≫ P.split.inv

/-- The projection to the second summand. -/
def projTarget : X ⟶ P.target := P.split.hom ≫ biprod.snd ≫ biprod.fst

/-- The projection to the third summand. -/
def projRest : X ⟶ P.rest := P.split.hom ≫ biprod.snd ≫ biprod.snd

variable [HasZeroObject V]

open ZeroObject

/-- The splitting of `X ≅ B ⊞ C` with first summand `B` and third summand `C`. -/
def start {B C : V} (e : X ≅ B ⊞ C) : Piece X where
  source := B
  target := 0
  rest := C
  split := e ≪≫ biprod.mapIso (Iso.refl B)
    { hom := biprod.inr
      inv := biprod.snd
      hom_inv_id := by simp
      inv_hom_id := by ext; simp }

/-- The splitting of `X ≅ D ⊞ E` with second summand `D` and third summand `E`. -/
def stop {D E : V} (e : X ≅ D ⊞ E) : Piece X where
  source := 0
  target := D
  rest := E
  split := e ≪≫
    { hom := biprod.inr
      inv := biprod.snd
      hom_inv_id := by simp
      inv_hom_id := by ext <;> simp }

/-- The splitting of `X` with third summand `X`. -/
def all (X : V) : Piece X where
  source := 0
  target := 0
  rest := X
  split :=
    { hom := biprod.inr ≫ biprod.inr
      inv := biprod.snd ≫ biprod.snd
      hom_inv_id := by simp
      inv_hom_id := by ext; simp }

theorem inclSource_start {B C : V} (e : X ≅ B ⊞ C) :
    (start e).inclSource = biprod.inl ≫ e.inv := by
  have h : (biprod.inl : B ⟶ B ⊞ (0 : V) ⊞ C) ≫ biprod.map (𝟙 B) biprod.snd ≫ e.inv =
      biprod.inl ≫ e.inv := by simp
  exact h

theorem inclRest_start {B C : V} (e : X ≅ B ⊞ C) :
    (start e).inclRest = biprod.inr ≫ e.inv := by
  have h : (biprod.inr : C ⟶ (0 : V) ⊞ C) ≫ biprod.inr ≫ biprod.map (𝟙 B) biprod.snd ≫ e.inv =
      biprod.inr ≫ e.inv := by simp
  exact h

theorem projRest_start {B C : V} (e : X ≅ B ⊞ C) :
    (start e).projRest = e.hom ≫ biprod.snd := by
  have h : (e.hom ≫ biprod.map (𝟙 B) (biprod.inr : C ⟶ (0 : V) ⊞ C)) ≫ biprod.snd ≫ biprod.snd =
      e.hom ≫ biprod.snd := by simp
  exact h

theorem inclRest_stop {D E : V} (e : X ≅ D ⊞ E) : (stop e).inclRest = biprod.inr ≫ e.inv := by
  have h : (biprod.inr : E ⟶ D ⊞ E) ≫ (biprod.inr : _ ⟶ (0 : V) ⊞ D ⊞ E) ≫ biprod.snd ≫ e.inv =
      biprod.inr ≫ e.inv := by simp
  exact h

theorem projTarget_stop {D E : V} (e : X ≅ D ⊞ E) :
    (stop e).projTarget = e.hom ≫ biprod.fst := by
  have h : (e.hom ≫ (biprod.inr : _ ⟶ (0 : V) ⊞ D ⊞ E)) ≫ biprod.snd ≫ biprod.fst =
      e.hom ≫ biprod.fst := by simp
  exact h

theorem projRest_stop {D E : V} (e : X ≅ D ⊞ E) : (stop e).projRest = e.hom ≫ biprod.snd := by
  have h : (e.hom ≫ (biprod.inr : _ ⟶ (0 : V) ⊞ D ⊞ E)) ≫ biprod.snd ≫ biprod.snd =
      e.hom ≫ biprod.snd := by simp
  exact h

theorem inclRest_all : (all X).inclRest = 𝟙 X := by
  have h : (biprod.inr : X ⟶ (0 : V) ⊞ X) ≫ (biprod.inr : _ ⟶ (0 : V) ⊞ (0 : V) ⊞ X) ≫
      biprod.snd ≫ biprod.snd = 𝟙 X := by simp
  exact h

theorem projRest_all : (all X).projRest = 𝟙 X := by
  have h : ((biprod.inr : X ⟶ (0 : V) ⊞ X) ≫ (biprod.inr : _ ⟶ (0 : V) ⊞ (0 : V) ⊞ X)) ≫
      biprod.snd ≫ biprod.snd = 𝟙 X := by simp
  exact h

theorem exists_iso_start {B C : V} (e : X ≅ B ⊞ C) (h : P = start e) :
    ∃ (s : P.source ≅ B) (a : P.rest ≅ C), P.inclSource = s.hom ≫ biprod.inl ≫ e.inv ∧
      P.inclRest = a.hom ≫ biprod.inr ≫ e.inv ∧ P.projRest = e.hom ≫ biprod.snd ≫ a.inv := by
  subst h
  refine ⟨Iso.refl B, Iso.refl C, ?_, ?_, ?_⟩
  · exact (inclSource_start e).trans (Category.id_comp _).symm
  · exact (inclRest_start e).trans (Category.id_comp _).symm
  · exact (projRest_start e).trans (congrArg _ (Category.comp_id _).symm)

theorem exists_iso_stop {D E : V} (e : X ≅ D ⊞ E) (h : P = stop e) :
    ∃ (t : P.target ≅ D) (b : P.rest ≅ E), P.projTarget = e.hom ≫ biprod.fst ≫ t.inv ∧
      P.inclRest = b.hom ≫ biprod.inr ≫ e.inv ∧ P.projRest = e.hom ≫ biprod.snd ≫ b.inv := by
  subst h
  refine ⟨Iso.refl D, Iso.refl E, ?_, ?_, ?_⟩
  · exact (projTarget_stop e).trans (congrArg _ (Category.comp_id _).symm)
  · exact (inclRest_stop e).trans (Category.id_comp _).symm
  · exact (projRest_stop e).trans (congrArg _ (Category.comp_id _).symm)

theorem exists_iso_all (h : P = all X) :
    ∃ z : P.rest ≅ X, P.inclRest = z.hom ∧ P.projRest = z.inv := by
  subst h
  exact ⟨Iso.refl X, inclRest_all, projRest_all⟩

end Piece

variable [HasZeroObject V] (K : CochainComplex V ℤ) (n : ℤ) {B C D E : V} (e : K.X n ≅ B ⊞ C)
  (e' : K.X (n + 1) ≅ D ⊞ E)

/-- The splittings of the objects of `K` for the elimination of one isomorphism. -/
def piece (i : ℤ) : Piece (K.X i) :=
  if h : i = n then h ▸ Piece.start e
  else if h : i = n + 1 then h ▸ Piece.stop e' else Piece.all (K.X i)

theorem piece_self : piece K n e e' n = Piece.start e := dif_pos rfl

theorem piece_succ : piece K n e e' (n + 1) = Piece.stop e' := by
  rw [piece, dif_neg (by lia), dif_pos rfl]

theorem piece_of_ne {i : ℤ} (h : i ≠ n) (h' : i ≠ n + 1) :
    piece K n e e' i = Piece.all (K.X i) := by
  rw [piece, dif_neg h, dif_neg h']

open ZeroObject in
theorem isZero_piece_source {i : ℤ} (h : i ≠ n) : IsZero (piece K n e e' i).source := by
  by_cases h' : i = n + 1
  · subst h'
    rw [piece_succ]
    exact isZero_zero V
  · rw [piece_of_ne K n e e' h h']
    exact isZero_zero V

open ZeroObject in
theorem isZero_piece_target {i : ℤ} (h : i ≠ n + 1) : IsZero (piece K n e e' i).target := by
  by_cases h' : i = n
  · subst h'
    rw [piece_self]
    exact isZero_zero V
  · rw [piece_of_ne K n e e' h' h]
    exact isZero_zero V

variable (hφ : IsIso (biprod.inl ≫ e.inv ≫ K.d n (n + 1) ≫ e'.hom ≫ biprod.fst))

/-- The Gaussian elimination that cancels the component `B ⟶ D` of the differential from `n` to
`n + 1` and nothing else. -/
def single : GaussianElimination K where
  source i := (piece K n e e' i).source
  target i := (piece K n e e' i).target
  rest i := (piece K n e e' i).rest
  split i := (piece K n e e' i).split
  isIso i j h := by
    obtain rfl : i + 1 = j := h
    by_cases hi : i = n
    · subst hi
      have h3 : IsIso ((piece K i e e' i).inclSource ≫ K.d i (i + 1) ≫
          (piece K i e e' (i + 1)).projTarget) := by
        rw [piece_self, piece_succ, Piece.inclSource_start, Piece.projTarget_stop]
        have h4 : IsIso ((biprod.inl ≫ e.inv) ≫ K.d i (i + 1) ≫ e'.hom ≫ biprod.fst) := by
          simpa only [Category.assoc] using hφ
        exact h4
      simpa [Piece.inclSource, Piece.projTarget] using h3
    · have h1 := isZero_piece_source K n e e' hi
      have h2 : IsZero (piece K n e e' (i + 1)).target :=
        isZero_piece_target K n e e' (by lia)
      exact ⟨0, h1.eq_of_src _ _, h2.eq_of_src _ _⟩
  isZero_source i h := (h (i + 1) rfl).elim
  isZero_target j h := (h (j - 1) (by simp)).elim

include hφ in
/-- The summands of the elimination of one isomorphism. -/
theorem exists_summands :
    ∃ (S : GaussianElimination K) (s : S.source n ≅ B) (a : S.rest n ≅ C) (t : S.target (n + 1) ≅ D)
      (b : S.rest (n + 1) ≅ E) (z : ∀ i, i ≠ n → i ≠ n + 1 → (S.rest i ≅ K.X i)),
      (∀ i, i ≠ n → IsZero (S.source i)) ∧ S.inclSource n = s.hom ≫ biprod.inl ≫ e.inv ∧
      S.inclRest n = a.hom ≫ biprod.inr ≫ e.inv ∧ S.projRest n = e.hom ≫ biprod.snd ≫ a.inv ∧
      S.projTarget (n + 1) = e'.hom ≫ biprod.fst ≫ t.inv ∧
      S.inclRest (n + 1) = b.hom ≫ biprod.inr ≫ e'.inv ∧
      S.projRest (n + 1) = e'.hom ≫ biprod.snd ≫ b.inv ∧
      ∀ i h h', S.inclRest i = (z i h h').hom ∧ S.projRest i = (z i h h').inv := by
  obtain ⟨s, a, h1, h2, h3⟩ := Piece.exists_iso_start _ e (piece_self K n e e')
  obtain ⟨t, b, h4, h5, h6⟩ := Piece.exists_iso_stop _ e' (piece_succ K n e e')
  choose z hz using fun (i : ℤ) (h : i ≠ n) (h' : i ≠ n + 1) =>
    Piece.exists_iso_all _ (piece_of_ne K n e e' h h')
  exact ⟨single K n e e' hφ, s, a, t, b, z, fun i => isZero_piece_source K n e e', h1, h2, h3, h4,
    h5, h6, hz⟩

end Published.Homology.GaussianElimination
