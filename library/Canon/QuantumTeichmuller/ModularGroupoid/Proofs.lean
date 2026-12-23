/-
Proof of the relations between flips in the modular groupoid of a surface (Chekhov and Fock).
-/
import Canon.QuantumTeichmuller.ModularGroupoid.Statements
import Canon.Lemmas.QuantumTeichmuller.MarkedEmbedding
import Canon.Lemmas.FareySet.FlipCommute
import Canon.Lemmas.FareySet.FlipExistence
import Canon.Lemmas.FareySet.FlipInnerEdge

/-!
# Proof of the relations between flips in the modular groupoid

The statement is `QuantumTeichmuller.isFlip_modularHom_comp` (Chekhov and Fock, Proposition 0.1:
the relations R.2, R.4 and R.5 between flips).
-/

namespace QuantumTeichmuller

open CategoryTheory FareySet FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E}

/-- The relations R.2, R.4 and R.5 between flips in the modular groupoid.

Route: the published proof cites no earlier result: it calls R.2 and R.4 obvious and reads R.5
off the picture of the five triangulations of a pentagon, in the dual picture where a flip
replaces one diagonal of a quadrilateral by the other.  The proof here is that picture, on the
Farey set; the action has the laws of a deck action, which the triangulation carries
(`FareySet.IdealTriangulation.isFareyAction`).  An inner edge with no corner of a face between
it and itself is the diagonal of a square none of whose sides is a lift of it, so that it can
be flipped (`FareySet.IdealTriangulation.exists_isFlip_of_isInnerEdge`).  The triangulations of
the square and of the pentagon of flips are produced by
`FareySet.IdealTriangulation.IsFlip.exists_isFlip_of_cornerCount_eq_zero` and
`FareySet.IdealTriangulation.IsFlip.exists_isFlip_of_cornerCount_add_eq_one`, from the existence
of the flip in the diagonal of a square,
`FareySet.IdealTriangulation.IsFlippableSquare.exists_isFlip`, and the uniqueness of its result,
`FareySet.IdealTriangulation.IsFlip.unique`.  The composites are then equal whatever the markings,
since `|Γ, Γ'| ≫ |Γ', Γ''| = |Γ, Γ''|` for all embedded marked graphs
(`FareySet.MarkedEmbedding.hom_comp_hom`).
Departure: none from the published argument; what the source leaves to the figure is proved, namely
that the flips exist and that the indices of the two edges come out exchanged after the fifth
flip. -/
theorem isFlip_modularHom_comp_proved {ι : Type*} [DecidableEq ι] {a : modularGroupoid G p cusp ι}
    (Γ : MarkedEmbedding a) :
    (∀ T : IdealTriangulation G p cusp ι,
      ∃ (b : modularGroupoid G p cusp ι) (Γ' : MarkedEmbedding b), Γ'.image = T) ∧
    (∀ α : ι, Γ.image.IsInnerEdge α → Γ.image.cornerCount α α = 0 →
      ∃ Tα : IdealTriangulation G p cusp ι, Γ.image.IsFlip Tα α ∧
        (∀ T' : IdealTriangulation G p cusp ι, Γ.image.IsFlip T' α → T' = Tα) ∧
        Tα.IsFlip Γ.image α ∧
        (∀ T' : IdealTriangulation G p cusp ι, Tα.IsFlip T' α → T' = Γ.image) ∧
        ∀ (b : modularGroupoid G p cusp ι) (Γα : MarkedEmbedding b) (π : Equiv.Perm ι),
          Γα.image = Tα.reindex π → Γ.hom Γα ≫ Γα.hom Γ = 𝟙 a) ∧
    (∀ α β : ι, α ≠ β → Γ.image.IsInnerEdge α → Γ.image.cornerCount α α = 0 →
      Γ.image.IsInnerEdge β → Γ.image.cornerCount β β = 0 →
      Γ.image.cornerCount α β = 0 → Γ.image.cornerCount β α = 0 →
      ∃ Tα Tβ Tαβ : IdealTriangulation G p cusp ι,
        Γ.image.IsFlip Tα α ∧ Γ.image.IsFlip Tβ β ∧ Tβ.IsFlip Tαβ α ∧ Tα.IsFlip Tαβ β ∧
        ∀ (b₁ b₂ b₃ : modularGroupoid G p cusp ι) (Γα : MarkedEmbedding b₁)
          (Γβ : MarkedEmbedding b₂) (Γαβ : MarkedEmbedding b₃) (π₁ π₂ π₃ : Equiv.Perm ι),
          Γα.image = Tα.reindex π₁ → Γβ.image = Tβ.reindex π₂ → Γαβ.image = Tαβ.reindex π₃ →
          Γαβ.hom Γα ≫ Γα.hom Γ = Γαβ.hom Γβ ≫ Γβ.hom Γ) ∧
    ∀ α β : ι, α ≠ β → Γ.image.IsInnerEdge α → Γ.image.cornerCount α α = 0 →
      Γ.image.IsInnerEdge β → Γ.image.cornerCount β β = 0 →
      Γ.image.cornerCount α β + Γ.image.cornerCount β α = 1 →
      ∃ Tα Tβ Tβα Tαβ : IdealTriangulation G p cusp ι,
        Γ.image.IsFlip Tα α ∧ Γ.image.IsFlip Tβ β ∧ Tα.IsFlip Tβα β ∧ Tβ.IsFlip Tαβ α ∧
        Tβα.IsFlip (Tαβ.reindex (Equiv.swap α β)) α ∧
        ∀ (b₁ b₂ b₃ b₄ : modularGroupoid G p cusp ι) (Γα : MarkedEmbedding b₁)
          (Γβα : MarkedEmbedding b₂) (Γαβ : MarkedEmbedding b₃) (Γβ : MarkedEmbedding b₄)
          (π₁ π₂ π₃ π₄ : Equiv.Perm ι), Γα.image = Tα.reindex π₁ → Γβα.image = Tβα.reindex π₂ →
          Γαβ.image = Tαβ.reindex π₃ → Γβ.image = Tβ.reindex π₄ →
          Γ.hom Γα ≫ Γα.hom Γβα ≫ Γβα.hom Γαβ ≫ Γαβ.hom Γβ ≫ Γβ.hom Γ = 𝟙 a := by
  have := Γ.image.isFareyAction
  have hflip {U : IdealTriangulation G p cusp ι} {k : ι} {v₁ v₂ v₃ v₄ : C}
      (hq : U.IsLiftedSquare v₁ v₂ v₃ v₄) (hk : U.label s(v₂, v₄) = some k)
      (h₁ : U.label s(v₁, v₂) ≠ some k) (h₂ : U.label s(v₂, v₃) ≠ some k)
      (h₃ : U.label s(v₃, v₄) ≠ some k) (h₄ : U.label s(v₄, v₁) ≠ some k) :
      ∃ U' : IdealTriangulation G p cusp ι, U.IsFlip U' k :=
    (IsFlippableSquare.exists_isFlip ⟨hq, hk, h₁, h₂, h₃, h₄⟩).imp fun _ h => h.1
  have hcomp {a b c : modularGroupoid G p cusp ι} (x : MarkedEmbedding a) (y : MarkedEmbedding b)
      (z : MarkedEmbedding c) : x.hom y ≫ y.hom z = x.hom z := x.hom_comp_hom y z
  refine ⟨fun T => ⟨_, MarkedEmbedding.exists_image_eq rfl⟩, fun α hα hα' => ?_,
    fun α β hne hα hα' hβ hβ' h h' => ?_, fun α β hne hα hα' hβ hβ' h => ?_⟩
  · obtain ⟨Tα, hT⟩ := Γ.image.exists_isFlip_of_isInnerEdge hα hα'
    exact ⟨Tα, hT, fun _ hT' => hT'.unique hT, hT.symm, fun _ hT' => hT'.unique hT.symm,
      fun _ Γα _ _ => by rw [hcomp, Γ.hom_self]⟩
  · obtain ⟨Tα, hTα⟩ := Γ.image.exists_isFlip_of_isInnerEdge hα hα'
    obtain ⟨Tβ, hTβ⟩ := Γ.image.exists_isFlip_of_isInnerEdge hβ hβ'
    obtain ⟨Tαβ, hT, hT'⟩ :=
      hTα.exists_isFlip_of_cornerCount_eq_zero (fun _ _ _ _ _ _ => hflip) hTβ hne h h'
    exact ⟨Tα, Tβ, Tαβ, hTα, hTβ, hT, hT', fun _ _ _ _ _ _ _ _ _ _ _ _ => by rw [hcomp, hcomp]⟩
  · obtain ⟨Tα, hTα⟩ := Γ.image.exists_isFlip_of_isInnerEdge hα hα'
    obtain ⟨Tβ, hTβ⟩ := Γ.image.exists_isFlip_of_isInnerEdge hβ hβ'
    obtain ⟨Tβα, Tαβ, hT, hT', hT''⟩ :=
      hTα.exists_isFlip_of_cornerCount_add_eq_one (fun _ _ _ _ _ _ => hflip) hTβ hne h
    exact ⟨Tα, Tβ, Tβα, Tαβ, hTα, hTβ, hT, hT', hT'',
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by simp only [hcomp, Γ.hom_self]⟩

end QuantumTeichmuller
