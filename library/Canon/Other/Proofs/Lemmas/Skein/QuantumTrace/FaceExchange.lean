import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.FaceValue

/-!
# Braids that exchange ends of different sides

A matrix exchanges two rows of ends when putting it on top of any biangle turns the value at the
first row into that at the second. Crossings between the two sides do, and such matrices compose
and juxtapose, so braids made of these crossings do too; with the product of rows side by side
this makes the face functional multiplicative.
-/

noncomputable section

namespace Canon.QuantumTrace

open Finset UnorientedVirtualTangleDiagram

variable {R : Type*} [CommRing R] {ω : Rˣ} {A : Type*} [Ring A] [Algebra R A]
  (W : RowWeights ω A) {a m : ℕ}

/-- A matrix that exchanges two rows does so on top of every matrix. -/
theorem faceValue_mul_of_exchange {X : Matrix (Fin m → ℤˣ) (Fin m → ℤˣ) R}
    {E E' : Fin m → Bool × ℤˣ} (h : ∀ t, faceValue W X t E' = faceValue W 1 t E)
    (M : Matrix (Fin a → ℤˣ) (Fin m → ℤˣ) R) (s : Fin a → ℤˣ) :
    faceValue W (M * X) s E' = faceValue W M s E := by
  conv_rhs => rw [← Matrix.mul_one M, faceValue_mul]
  rw [faceValue_mul]
  simp only [h]

/-- Exchanges one after the other exchange. -/
theorem faceValue_exchange_trans {X Y : Matrix (Fin m → ℤˣ) (Fin m → ℤˣ) R}
    {E E' E'' : Fin m → Bool × ℤˣ} (h : ∀ t, faceValue W X t E' = faceValue W 1 t E)
    (h' : ∀ t, faceValue W Y t E'' = faceValue W 1 t E') (t : Fin m → ℤˣ) :
    faceValue W (X * Y) t E'' = faceValue W 1 t E := by
  rw [faceValue_mul_of_exchange W h', h]

/-- Exchanges side by side exchange. -/
theorem faceValue_exchange_append {m' : ℕ} {X : Matrix (Fin m → ℤˣ) (Fin m → ℤˣ) R}
    {Y : Matrix (Fin m' → ℤˣ) (Fin m' → ℤˣ) R}
    {Z : Matrix (Fin (m + m') → ℤˣ) (Fin (m + m') → ℤˣ) R}
    {E E' : Fin m → Bool × ℤˣ} {F F' : Fin m' → Bool × ℤˣ}
    (hZ : ∀ s s' t t', Z (Fin.append s s') (Fin.append t t') = X s t * Y s' t')
    (h : ∀ t, faceValue W X t E' = faceValue W 1 t E)
    (h' : ∀ t, faceValue W Y t F' = faceValue W 1 t F) (t : Fin (m + m') → ℤˣ) :
    faceValue W Z t (Fin.append E' F') = faceValue W 1 t (Fin.append E F) := by
  have h1 : ∀ s s' t t', (1 : Matrix (Fin (m + m') → ℤˣ) (Fin (m + m') → ℤˣ) R)
      (Fin.append s s') (Fin.append t t') =
      (1 : Matrix (Fin m → ℤˣ) (Fin m → ℤˣ) R) s t *
        (1 : Matrix (Fin m' → ℤˣ) (Fin m' → ℤˣ) R) s' t' := fun s s' t t' => by
    have hinj : Fin.append s s' = Fin.append t t' ↔ s = t ∧ s' = t' :=
      ⟨fun e => ⟨funext fun i => by simpa using congrFun e (Fin.castAdd m' i),
        funext fun i => by simpa using congrFun e (Fin.natAdd m i)⟩,
        fun ⟨e, e'⟩ => by rw [e, e']⟩
    simp only [Matrix.one_apply, hinj, ite_and]
    split_ifs <;> simp
  rw [← Fin.append_castAdd_natAdd (f := t), faceValue_append W hZ, faceValue_append W h1,
    h, h']

/-- The crossing that carries an end flagged `false` below past one flagged `true`. -/
theorem faceValue_singleCrossing (x y : ℤˣ) (t : Fin 2 → ℤˣ) :
    faceValue W (biangleMatrix (n := 2) (m := 2) ω (singleCrossing false)) t
        ![(true, x), (false, y)] = faceValue W 1 t ![(false, y), (true, x)] := by
  have hins : ∀ p q : Bool × ℤˣ,
      PlanarMatching.insertColours (0 : Fin 1) p q ![] = ![p, q] := fun p q => by
    apply List.ofFn_injective
    rw [PlanarMatching.ofFn_insertColours]
    rfl
  have h := faceValue_exchange' W (0 : Fin 1) (1 : Matrix (Fin 2 → ℤˣ) (Fin 2 → ℤˣ) R) t x y ![]
  rw [hins, hins, Matrix.one_mul] at h
  rw [biangleMatrix_singleCrossing, ← h]

/-- The functional of a tangle put above another: the two side by side with an exchanging braid
on top have the product of the values, the lower factor first. -/
theorem faceValue_mul_append {a' m' : ℕ} {M : Matrix (Fin a → ℤˣ) (Fin m → ℤˣ) R}
    {M' : Matrix (Fin a' → ℤˣ) (Fin m' → ℤˣ) R}
    {N : Matrix (Fin (a + a') → ℤˣ) (Fin (m + m') → ℤˣ) R}
    (hN : ∀ s s' t t', N (Fin.append s s') (Fin.append t t') = M s t * M' s' t')
    {X : Matrix (Fin (m + m') → ℤˣ) (Fin (m + m') → ℤˣ) R} {E : Fin m → Bool × ℤˣ}
    {E' : Fin m' → Bool × ℤˣ} {G : Fin (m + m') → Bool × ℤˣ}
    (hX : ∀ t, faceValue W X t G = faceValue W 1 t (Fin.append E E')) (s : Fin a → ℤˣ)
    (s' : Fin a' → ℤˣ) :
    faceValue W (N * X) (Fin.append s s') G =
      faceValue W M s E * faceValue W M' s' E' := by
  rw [faceValue_mul_of_exchange W hX, faceValue_append W hN]

end Canon.QuantumTrace
