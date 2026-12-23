import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.FaceExchange
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.FaceRelations
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.ModelEnds
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.Relabel
import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.BoundaryChart
import Canon.Other.Proofs.Lemmas.Skein.TangleSupport

/-!
# The model value under isotopy and the stated skein relations

The value of a stated tangle over the model triangle is kept by isotopies. It reverses stacking
and satisfies each relation of the stated skein algebra as soon as the matrices of the slab bands
satisfy the relation that lies behind it.

## Main results

* `Canon.QuantumTrace.modelValue_eq_of_isIsotopic`: invariance under isotopy.
* `Canon.QuantumTrace.modelValue_stack`, `modelValue_linear`, `modelValue_capExtension`,
  `modelValue_boundaryTriple`: the relations from those of the slab bands.
-/

noncomputable section

open Set Sum
open scoped Manifold

namespace Canon.QuantumTrace

open Skein StripModel PlanarMatching

variable {R : Type*} [CommRing R] {ω : Rˣ} {A : Type*} [Ring A] [Algebra R A] {W : RowWeights ω A}
  {α α' β : StatedTangle (surface false).punctured}

/-- A renumbered and reversed end is at the corresponding side of its arc. -/
theorem finTwoEquiv_relabelEnd {a a' : ℕ} (σ : Fin a ≃ Fin a') (r : Fin a → Bool) (i : Fin a)
    (b : Fin 2) : finTwoEquiv (relabelEnd σ r (i, b)).2 = xor (r i) (finTwoEquiv b) := by
  cases h : r i <;> fin_cases b <;> simp [relabelEnd, h] <;> rfl

/-- One step of isotopy keeps the value. -/
theorem modelValue_eq_of_isotopyStep (h : StatedTangle.IsotopyStep α α') :
    modelValue W α = modelValue W α' := by
  obtain ⟨σ, r, hiso, hs⟩ := h
  obtain ⟨n, m, e, he⟩ := exists_isTangleNumbering α.toTangle
  obtain ⟨e', τ, r', he', hcomp, hflag, hhom⟩ := exists_slabHomotopic_of_isotopicVia hiso he
  have hsymm : ∀ x, e'.symm x = relabelEnd σ r (e.symm x) := fun x => by
    rw [← hcomp]
    simp
  have hsign : ∀ x, endSigns α' (e'.symm x) = endSigns α (e.symm x) := fun x => by
    rw [hsymm]
    obtain ⟨i, b⟩ := e.symm x
    exact (congrArg (fun z => α'.state (σ i, z)) (finTwoEquiv_relabelEnd σ r i b)).trans
      (hs i (finTwoEquiv b))
  have hband : slabValue ω e (tangleSlab α.toTangle) = slabValue ω e' (tangleSlab α'.toTangle) := by
    have hrel := slabValue_relabel ω (σ := σ) (τ := τ) (r := r) (r' := r')
      (IsTangleNumbering.isSlabBand he')
    rw [hcomp] at hrel
    exact (slabValue_eq_of_homotopic ω hhom).trans hrel
  have hbot : bottomSigns e' (endSigns α') = bottomSigns e (endSigns α) := funext fun j => hsign _
  have hrow : rowEnds e' (slabFlag (bandOf α'.toTangle)) (endSigns α') =
      rowEnds e (slabFlag (bandOf α.toTangle)) (endSigns α) :=
    funext fun j => Prod.ext (hflag j) (hsign _)
  rw [modelValue_eq he, modelValue_eq he', hband, hbot, hrow]

/-- Isotopic stated tangles have one value. -/
theorem modelValue_eq_of_isIsotopic (h : α.IsIsotopic α') : modelValue W α = modelValue W α' := by
  induction h with
  | rel _ _ h => exact modelValue_eq_of_isotopyStep h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- When the slab band of a stack is the two side by side with an exchange on top, the value of
the stack is the product of the values, the lower factor first. -/
theorem modelValue_stack {nα mα nβ mβ : ℕ} {eα : Fin α.numArcs × Fin 2 ≃ Fin nα ⊕ Fin mα}
    {eβ : Fin β.numArcs × Fin 2 ≃ Fin nβ ⊕ Fin mβ}
    {e : Fin (α.stack β).numArcs × Fin 2 ≃ Fin (nβ + nα) ⊕ Fin (mβ + mα)}
    (hα : IsTangleNumbering α.toTangle eα) (hβ : IsTangleNumbering β.toTangle eβ)
    (he : IsTangleNumbering (α.stack β).toTangle e)
    (hbot : bottomSigns e (endSigns (α.stack β)) =
      Fin.append (bottomSigns eβ (endSigns β)) (bottomSigns eα (endSigns α)))
    {N : Matrix (Fin (nβ + nα) → ℤˣ) (Fin (mβ + mα) → ℤˣ) R}
    {X : Matrix (Fin (mβ + mα) → ℤˣ) (Fin (mβ + mα) → ℤˣ) R}
    (hN : ∀ s s' t t', N (Fin.append s s') (Fin.append t t') =
      slabValue ω eβ (tangleSlab β.toTangle) s t * slabValue ω eα (tangleSlab α.toTangle) s' t')
    (hX : ∀ t, faceValue W X t (rowEnds e (slabFlag (bandOf (α.stack β).toTangle))
        (endSigns (α.stack β))) =
      faceValue W 1 t (Fin.append (rowEnds eβ (slabFlag (bandOf β.toTangle)) (endSigns β))
        (rowEnds eα (slabFlag (bandOf α.toTangle)) (endSigns α))))
    (hval : slabValue ω e (tangleSlab (α.stack β).toTangle) = N * X) :
    modelValue W (α.stack β) = modelValue W β * modelValue W α := by
  rw [modelValue_eq he, modelValue_eq hα, modelValue_eq hβ, hval, hbot]
  exact faceValue_mul_append W hN hX _ _

/-- A linear relation between the slab bands of stated tangles with the same signed ends is one
between their values. -/
theorem modelValue_linear {α₁ α₂ : StatedTangle (surface false).punctured}
    (h₁ : α.statedEnds = α₁.statedEnds) (h₂ : α.statedEnds = α₂.statedEnds) (c₁ c₂ : R)
    (h : ∀ (n m : ℕ) (e : Fin α.numArcs × Fin 2 ≃ Fin n ⊕ Fin m)
      (e₁ : Fin α₁.numArcs × Fin 2 ≃ Fin n ⊕ Fin m) (e₂ : Fin α₂.numArcs × Fin 2 ≃ Fin n ⊕ Fin m),
      IsTangleNumbering α.toTangle e → IsTangleNumbering α₁.toTangle e₁ →
      IsTangleNumbering α₂.toTangle e₂ → slabValue ω e (tangleSlab α.toTangle) =
        c₁ • slabValue ω e₁ (tangleSlab α₁.toTangle) +
          c₂ • slabValue ω e₂ (tangleSlab α₂.toTangle)) :
    modelValue W α = c₁ • modelValue W α₁ + c₂ • modelValue W α₂ := by
  obtain ⟨n, m, e, he⟩ := exists_isTangleNumbering α.toTangle
  obtain ⟨π₁, hπ₁, hs₁⟩ := exists_endEquiv_of_statedEnds_eq h₁
  obtain ⟨π₂, hπ₂, hs₂⟩ := exists_endEquiv_of_statedEnds_eq h₂
  obtain ⟨he₁, hb₁, hr₁⟩ := he.comp_of_ends π₁ hπ₁ hs₁
  obtain ⟨he₂, hb₂, hr₂⟩ := he.comp_of_ends π₂ hπ₂ hs₂
  rw [modelValue_eq he, modelValue_eq he₁, modelValue_eq he₂, hb₁, hr₁, hb₂, hr₂,
    h n m e _ _ he he₁ he₂, faceValue_add, faceValue_smul, faceValue_smul]

/-- A multiple relation between the slab bands of stated tangles with the same signed ends is one
between their values. -/
theorem modelValue_smul (h₁ : α.statedEnds = β.statedEnds) (c : R)
    (h : ∀ (n m : ℕ) (e : Fin α.numArcs × Fin 2 ≃ Fin n ⊕ Fin m)
      (e' : Fin β.numArcs × Fin 2 ≃ Fin n ⊕ Fin m),
      IsTangleNumbering α.toTangle e → IsTangleNumbering β.toTangle e' →
      slabValue ω e (tangleSlab α.toTangle) = c • slabValue ω e' (tangleSlab β.toTangle)) :
    modelValue W α = c • modelValue W β := by
  rw [modelValue_linear h₁ h₁ c 0 fun n m e e₁ _ he he₁ _ => by
    rw [h n m e e₁ he he₁, zero_smul, add_zero], zero_smul, add_zero]

/-- The signed points of two ends in a column, as a family indexed by the lower and the higher. -/
theorem columnEnds_pair {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] (π : EuclideanSpace ℝ (Fin 3) → F) (c r : ℝ)
    (lo hi : EuclideanSpace ℝ (Fin 3)) (ε ε' : ℤˣ) :
    columnEnds π c r {(hi, ε), (lo, ε')} =
      range fun k : Fin 2 => (column π c r (![lo, hi] k), ![ε', ε] k) := by
  ext z
  simp only [columnEnds, image_pair, mem_insert_iff, mem_singleton_iff, mem_range,
    Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> rintro (rfl | rfl) <;> simp

/-- The points of a column at the edge of a half plane chart are on the edge of its centre. -/
theorem sameBoundaryEdge_column {ψ : EuclideanHalfSpace 2 → (surface false).punctured}
    (hψ : IsPositiveHalfPlaneChart (surface false).puncturedOrientation ψ) {c r : ℝ}
    {p q : EuclideanSpace ℝ (Fin 3)} (hp : p 0 = 0) (hq : q 0 = 0) :
    SameBoundaryEdge (column (ψ ∘ halfPlanePoint) c r p).1
      (column (ψ ∘ halfPlanePoint) c r q).1 :=
  hψ.sameBoundaryEdge (by simp [halfPlanePoint, hp]) (by simp [halfPlanePoint, hq])

/-- The lower and higher of the two ends of a small arc in a column. -/
abbrev capPoint (ψ : EuclideanHalfSpace 2 → (surface false).punctured) (c r : ℝ) (k : Fin 2) :
    (surface false).punctured × ℝ :=
  column (ψ ∘ halfPlanePoint) c r (![capLowEnd, capHighEnd] k)

/-- The lower and higher of the two ends of a boundary triple in a column. -/
abbrev strandPoint (ψ : EuclideanHalfSpace 2 → (surface false).punctured) (c r : ℝ) (k : Fin 2) :
    (surface false).punctured × ℝ :=
  column (ψ ∘ halfPlanePoint) c r (![strandLowEnd, strandHighEnd] k)

/-- A small arc added at an edge multiplies the value by the weight of a maximum, when its slab
band is the other with a maximum at the bottom or with a minimum and a curl at the top. -/
theorem modelValue_capExtension {ε ε' : ℤˣ}
    (h : IsCapExtension (surface false).puncturedOrientation ε ε' β α)
    (hbottom : ∀ (ψ : EuclideanHalfSpace 2 → (surface false).punctured) (c r : ℝ),
      IsPositiveHalfPlaneChart (surface false).puncturedOrientation ψ →
      IsColumn (ψ ∘ halfPlanePoint) halfBox c r β.support →
      IsHeightGap (ψ (halfPlanePoint 0)) c r β.support →
      AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r β.support β.statedEnds capModel
        {(capHighEnd, ε), (capLowEnd, ε')} α →
      ∀ (n m : ℕ) (i : Fin (n + 1)) (e : Fin β.numArcs × Fin 2 ≃ Fin n ⊕ Fin m)
        (e' : Fin α.numArcs × Fin 2 ≃ Fin (n + 2) ⊕ Fin m),
        IsTangleNumbering β.toTangle e → IsTangleNumbering α.toTangle e' →
        (∀ k, endCoord α.toTangle (e'.symm (inl (skipEquiv i (inl k)))) =
          coordAt false (capPoint ψ c r k)) →
        slabValue ω e' (tangleSlab α.toTangle) =
          weightMatrix (cupWeight ω) (capWeight ω) (capAt i) *
            slabValue ω e (tangleSlab β.toTangle))
    (htop : ∀ (ψ : EuclideanHalfSpace 2 → (surface false).punctured) (c r : ℝ),
      IsPositiveHalfPlaneChart (surface false).puncturedOrientation ψ →
      IsColumn (ψ ∘ halfPlanePoint) halfBox c r β.support →
      IsHeightGap (ψ (halfPlanePoint 0)) c r β.support →
      AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r β.support β.statedEnds capModel
        {(capHighEnd, ε), (capLowEnd, ε')} α →
      ∀ (n m : ℕ) (i : Fin (m + 1)) (e : Fin β.numArcs × Fin 2 ≃ Fin n ⊕ Fin m)
        (e' : Fin α.numArcs × Fin 2 ≃ Fin n ⊕ Fin (m + 2)),
        IsTangleNumbering β.toTangle e → IsTangleNumbering α.toTangle e' →
        (∀ k, endCoord α.toTangle (e'.symm (inr (skipEquiv i (inl k)))) =
          coordAt false (capPoint ψ c r k)) →
        slabValue ω e' (tangleSlab α.toTangle) = (((curlFactor ω)⁻¹ : Rˣ) : R) •
          (slabValue ω e (tangleSlab β.toTangle) *
            weightMatrix (cupWeight ω) (capWeight ω) (cupAt i))) :
    modelValue W α = capWeight ω ε' ε • modelValue W β := by
  obtain ⟨ψ, c, r, hψ, hcol, hgap, hag⟩ := h
  have hr := hcol.1
  have hbox : ∀ k, ![capLowEnd, capHighEnd] k ∈ halfBox := fun k => by
    fin_cases k <;>
      refine ⟨by simp [capLowEnd, capHighEnd], fun i => ?_⟩ <;> fin_cases i <;>
      simp [capLowEnd, capHighEnd] <;> norm_num
  have hα : α.statedEnds = β.statedEnds ∪ range fun k => (capPoint ψ c r k, ![ε', ε] k) := by
    rw [hag.2, columnEnds_pair]
  have hnew : ∀ k (p : β.End), (β.endPoint p).proj ≠ capPoint ψ c r k := fun k p he =>
    disjoint_left.1 hcol.2.2.2 ⟨_, β.toTangle.endPoint_mem_support p, he⟩
      (mem_image_of_mem _ (hbox k))
  have h0 : (capPoint ψ c r 0).2 = c - r / 4 := by simp [column, capLowEnd]; ring
  have h1 : (capPoint ψ c r 1).2 = c + r / 4 := by simp [column, capHighEnd]; ring
  have hedge : SameBoundaryEdge (capPoint ψ c r 0).1 (capPoint ψ c r 1).1 :=
    sameBoundaryEdge_column hψ (by simp [capLowEnd]) (by simp [capHighEnd])
  have hout : ∀ p : β.End, SameBoundaryEdge (capPoint ψ c r 0).1 (β.endPoint p).proj.1 →
      (β.endPoint p).proj.2 < (capPoint ψ c r 0).2 ∨
        (capPoint ψ c r 1).2 < (β.endPoint p).proj.2 := fun p hp => by
    have hz : SameBoundaryEdge (ψ (halfPlanePoint 0)) (capPoint ψ c r 0).1 :=
      hψ.sameBoundaryEdge (by simp [halfPlanePoint]) (by simp [halfPlanePoint, capLowEnd])
    have := hgap _ (β.toTangle.endPoint_mem_support p) (hz.trans hp)
    rw [h0, h1]
    simp only [mem_Ioo, not_and_or, not_lt] at this
    rcases this with h | h
    · exact .inl (lt_of_le_of_lt h (by linarith))
    · exact .inr (lt_of_lt_of_le (by linarith) h)
  obtain ⟨n, m, e, he⟩ := exists_isTangleNumbering β.toTangle
  rcases exists_numbering_insert hα hnew (by rw [h0, h1]; linarith) hedge hout he with
    ⟨-, i, e', he', hpos, hb, hrow⟩ | ⟨-, i, e', he', hpos, hb, hrow⟩
  · rw [modelValue_eq he', hbottom ψ c r hψ hcol hgap hag n m i e e' he he' hpos, hb, hrow,
      modelValue_eq he]
    exact faceValue_capExtension_bottom W i _ _ _ _ _
  · rw [modelValue_eq he', htop ψ c r hψ hcol hgap hag n m i e e' he he' hpos, hb, hrow,
      modelValue_eq he]
    exact faceValue_capExtension W i _ _ _ _ _ _

/-- An end of a tangle over the model triangle is determined by its coordinates. -/
theorem endCoord_injective (T : Skein.Tangle (surface false).punctured) :
    Function.Injective (endCoord T) := fun p q h => by
  have := T.endPoint_injective (coordAt_injective false h)
  exact Prod.ext (congrArg (·.1) this) (finTwoEquiv.injective (congrArg (·.2) this))

/-- A boundary triple gives its relation between the values, when the slab band with the turnback
is the other with a minimum at the bottom or with a maximum and a curl at the top. -/
theorem modelValue_boundaryTriple
    (h : IsBoundaryTriple (surface false).puncturedOrientation α α' β)
    (hbottom : ∀ (ψ : EuclideanHalfSpace 2 → (surface false).punctured) (c r : ℝ)
      (K : Set (FramedPoint (surface false).punctured))
      (E : Set (((surface false).punctured × ℝ) × ℤˣ)),
      IsPositiveHalfPlaneChart (surface false).puncturedOrientation ψ →
      IsColumn (ψ ∘ halfPlanePoint) halfBox c r K → IsHeightGap (ψ (halfPlanePoint 0)) c r K →
      AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E strandsModel
        {(strandHighEnd, -1), (strandLowEnd, 1)} α →
      AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E turnbackModel ∅ β →
      ∀ (n m : ℕ) (i : Fin (n + 1)) (e : Fin β.numArcs × Fin 2 ≃ Fin n ⊕ Fin m)
        (e' : Fin α.numArcs × Fin 2 ≃ Fin (n + 2) ⊕ Fin m),
        IsTangleNumbering β.toTangle e → IsTangleNumbering α.toTangle e' →
        (∀ k, endCoord α.toTangle (e'.symm (inl (skipEquiv i (inl k)))) =
          coordAt false (strandPoint ψ c r k)) →
        slabValue ω e (tangleSlab β.toTangle) =
          weightMatrix (cupWeight ω) (capWeight ω) (cupAt i) *
            slabValue ω e' (tangleSlab α.toTangle))
    (htop : ∀ (ψ : EuclideanHalfSpace 2 → (surface false).punctured) (c r : ℝ)
      (K : Set (FramedPoint (surface false).punctured))
      (E : Set (((surface false).punctured × ℝ) × ℤˣ)),
      IsPositiveHalfPlaneChart (surface false).puncturedOrientation ψ →
      IsColumn (ψ ∘ halfPlanePoint) halfBox c r K → IsHeightGap (ψ (halfPlanePoint 0)) c r K →
      AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E strandsModel
        {(strandHighEnd, -1), (strandLowEnd, 1)} α →
      AgreesInColumn (ψ ∘ halfPlanePoint) halfBox c r K E turnbackModel ∅ β →
      ∀ (n m : ℕ) (i : Fin (m + 1)) (e : Fin β.numArcs × Fin 2 ≃ Fin n ⊕ Fin m)
        (e' : Fin α.numArcs × Fin 2 ≃ Fin n ⊕ Fin (m + 2)),
        IsTangleNumbering β.toTangle e → IsTangleNumbering α.toTangle e' →
        (∀ k, endCoord α.toTangle (e'.symm (inr (skipEquiv i (inl k)))) =
          coordAt false (strandPoint ψ c r k)) →
        slabValue ω e (tangleSlab β.toTangle) = (curlFactor ω : R) •
          (slabValue ω e' (tangleSlab α.toTangle) *
            weightMatrix (cupWeight ω) (capWeight ω) (capAt i))) :
    modelValue W α = ((ω⁻¹ : Rˣ) : R) ^ 4 • modelValue W α' + (ω : R) • modelValue W β := by
  classical
  obtain ⟨ψ, c, r, K, E, hψ, hcol, hgap, hag, hag', hagβ⟩ := h
  have hr := hcol.1
  have hα : α.statedEnds = β.statedEnds ∪
      range fun k => (strandPoint ψ c r k, ![(1 : ℤˣ), -1] k) := by
    rw [hag.2, hagβ.2, columnEnds_pair, columnEnds, image_empty, union_empty]
  have hα' : α'.statedEnds = β.statedEnds ∪
      range fun k => (strandPoint ψ c r k, ![(-1 : ℤˣ), 1] k) := by
    rw [hag'.2, hagβ.2, columnEnds_pair, columnEnds, image_empty, union_empty]
  have huniq : ∀ {γ : StatedTangle (surface false).punctured} {P : (surface false).punctured × ℝ}
      {a b : ℤˣ}, (P, a) ∈ γ.statedEnds → (P, b) ∈ γ.statedEnds → a = b := by
    rintro γ P a b ⟨p, hp⟩ ⟨q, hq⟩
    have hpq : p = q :=
      γ.toTangle.endPoint_injective ((congrArg Prod.fst hp).trans (congrArg Prod.fst hq).symm)
    exact (congrArg Prod.snd hp).symm.trans ((congrArg γ.state hpq).trans (congrArg Prod.snd hq))
  have hαl : ∀ z ∈ β.statedEnds, z ∈ α.statedEnds := fun z hz => hα.symm ▸ Or.inl hz
  have hαr : ∀ k, (strandPoint ψ c r k, ![(1 : ℤˣ), -1] k) ∈ α.statedEnds := fun k =>
    hα.symm ▸ Or.inr ⟨k, rfl⟩
  have hαl' : ∀ z ∈ β.statedEnds, z ∈ α'.statedEnds := fun z hz => hα'.symm ▸ Or.inl hz
  have hαr' : ∀ k, (strandPoint ψ c r k, ![(-1 : ℤˣ), 1] k) ∈ α'.statedEnds := fun k =>
    hα'.symm ▸ Or.inr ⟨k, rfl⟩
  -- the ends outside the column miss its two ends, as the signs there differ
  have hnew : ∀ k (p : β.End), (β.endPoint p).proj ≠ strandPoint ψ c r k := fun k p he => by
    have hp : (strandPoint ψ c r k, β.state p) ∈ β.statedEnds := ⟨p, Prod.ext he rfl⟩
    have e1 := huniq (hαl _ hp) (hαr k)
    have e2 := huniq (hαl' _ hp) (hαr' k)
    rw [e1] at e2
    fin_cases k <;> simp at e2
  have h0 : (strandPoint ψ c r 0).2 = c - r / 4 := by simp [column, strandLowEnd]; ring
  have h1 : (strandPoint ψ c r 1).2 = c + r / 4 := by simp [column, strandHighEnd]; ring
  have hedge : SameBoundaryEdge (strandPoint ψ c r 0).1 (strandPoint ψ c r 1).1 :=
    sameBoundaryEdge_column hψ (by simp [strandLowEnd]) (by simp [strandHighEnd])
  have hout : ∀ p : β.End, SameBoundaryEdge (strandPoint ψ c r 0).1 (β.endPoint p).proj.1 →
      (β.endPoint p).proj.2 < (strandPoint ψ c r 0).2 ∨
        (strandPoint ψ c r 1).2 < (β.endPoint p).proj.2 := fun p hp => by
    obtain ⟨q, hq⟩ : ((β.endPoint p).proj, β.state p) ∈ α.statedEnds := hαl _ ⟨p, rfl⟩
    have hq' : (α.endPoint q).proj = (β.endPoint p).proj := congrArg Prod.fst hq
    have hne : ∀ k, (β.endPoint p).proj.2 ≠ (strandPoint ψ c r k).2 := fun k he => by
      obtain ⟨q', hqk⟩ := hαr k
      have hk : (α.endPoint q').proj = strandPoint ψ c r k := congrArg Prod.fst hqk
      refine α.isTangleBand.heights_ne q q' (fun e => hnew k p ?_) ?_ ?_
      · rw [← hq', e, hk]
      · show SameBoundaryEdge (α.endPoint q).proj.1 (α.endPoint q').proj.1
        rw [hq', hk]
        refine hp.symm.trans ?_
        fin_cases k
        exacts [hedge.trans hedge.symm, hedge]
      · show (α.endPoint q).proj.2 = (α.endPoint q').proj.2
        rw [hq', hk, he]
    have hmem : α.endPoint q ∈ α.support := α.toTangle.endPoint_mem_support q
    rw [hag.1] at hmem
    rcases hmem with hK | ⟨z, ⟨hz, -⟩, hzq⟩
    · have hz0 : SameBoundaryEdge (ψ (halfPlanePoint 0)) (α.endPoint q).proj.1 := by
        rw [hq']
        exact (hψ.sameBoundaryEdge (by simp [halfPlanePoint])
          (by simp [halfPlanePoint, strandLowEnd])).trans hp
      have := hgap _ hK hz0
      rw [show (α.endPoint q).height = (β.endPoint p).proj.2 from congrArg Prod.snd hq'] at this
      rw [h0, h1]
      simp only [mem_Ioo, not_and_or, not_lt] at this
      rcases this with h | h
      · exact .inl (lt_of_le_of_lt h (by linarith))
      · exact .inr (lt_of_lt_of_le (by linarith) h)
    · have hh : c + r * z 2 = (β.endPoint p).proj.2 :=
        (congrArg (fun f => f.proj.2) hzq).trans (congrArg Prod.snd hq')
      obtain ⟨hz1, hz2⟩ := hz
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hz1.trans (by norm_num : (1 : ℝ) / 16 = (1 / 4) ^ 2))
        with e | e
      · exact absurd (by rw [← hh, hz2, e, h0]; ring) (hne 0)
      · exact absurd (by rw [← hh, hz2, e, h1]; ring) (hne 1)
  -- `α'` is `α` with other signs
  have hpts : ∀ q : α.End, ∃ ε : ℤˣ, ((α.endPoint q).proj, ε) ∈ α'.statedEnds := fun q => by
    obtain h | ⟨k, hk⟩ : ((α.endPoint q).proj, α.state q) ∈ β.statedEnds ∪
        range fun k => (strandPoint ψ c r k, ![(1 : ℤˣ), -1] k) := hα ▸ mem_range_self q
    · exact ⟨_, hαl' _ h⟩
    · obtain ⟨hk, -⟩ := Prod.mk.inj hk
      exact ⟨_, hk ▸ hαr' k⟩
  choose st hst using hpts
  let α'' : StatedTangle (surface false).punctured := ⟨α.toTangle, st⟩
  have hiso : modelValue W α' = modelValue W α'' := by
    refine (modelValue_eq_of_isIsotopic (StatedTangle.isIsotopic_of_support_eq
      (show α''.support = α'.support from hag.1.trans hag'.1.symm) fun p q hpq => ?_)).symm
    exact huniq (γ := α') ⟨q, rfl⟩ (hpq ▸ hst p)
  have hα'' : α''.statedEnds = β.statedEnds ∪
      range fun k => (strandPoint ψ c r k, ![(-1 : ℤˣ), 1] k) := by
    rw [← hα']
    refine Subset.antisymm (range_subset_iff.2 hst) ?_
    rintro ⟨P, ε⟩ hP
    obtain ⟨q, rfl⟩ : ∃ q, (α.endPoint q).proj = P := by
      obtain h | ⟨k, hk⟩ : (P, ε) ∈ β.statedEnds ∪
          range fun k => (strandPoint ψ c r k, ![(-1 : ℤˣ), 1] k) := hα' ▸ hP
      · obtain ⟨q, hq⟩ := hαl _ h
        exact ⟨q, congrArg Prod.fst hq⟩
      · obtain ⟨q, hq⟩ := hαr k
        exact ⟨q, (congrArg Prod.fst hq).trans (congrArg Prod.fst hk)⟩
    exact ⟨q, Prod.ext rfl (huniq (hst q) hP)⟩
  obtain ⟨n, m, e, he⟩ := exists_isTangleNumbering β.toTangle
  have hlt : (strandPoint ψ c r 0).2 < (strandPoint ψ c r 1).2 := by rw [h0, h1]; linarith
  rcases exists_numbering_insert hα hnew hlt hedge hout he with
    ⟨hx, i, e', he', hpos, hb, hrow⟩ | ⟨hx, i, e', he', hpos, hb, hrow⟩ <;>
    rcases exists_numbering_insert hα'' hnew hlt hedge hout he with
      ⟨hx', i', e'', he'', hpos', hb', hrow'⟩ | ⟨hx', i', e'', he'', hpos', hb', hrow'⟩ <;>
    (try (rw [hx] at hx'; norm_num at hx'; done))
  all_goals
    obtain rfl : e' = e'' := IsEndNumbering.unique he' he''
    obtain rfl : i = i' := by
      have hp := endCoord_injective α.toTangle ((hpos 0).trans (hpos' 0).symm)
      have := congrArg Fin.val (by simpa using hp : skipEquiv i (inl 0) = skipEquiv i' (inl 0))
      simpa [Fin.ext_iff] using this
    rw [hiso, modelValue_eq he', modelValue_eq (α := α'') he'', modelValue_eq he, hb, hrow, hb',
      hrow']
  · rw [hbottom ψ c r K E hψ hcol hgap hag hagβ n m i e e' he he' hpos]
    exact faceValue_boundaryTriple_bottom W i _ _ _
  · rw [htop ψ c r K E hψ hcol hgap hag hagβ n m i e e' he he' hpos]
    exact faceValue_boundaryTriple W i _ _ _ _

end Canon.QuantumTrace
