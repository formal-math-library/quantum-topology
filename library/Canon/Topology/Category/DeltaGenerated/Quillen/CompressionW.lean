import Canon.Topology.Category.DeltaGenerated.Quillen.LiftW
import Canon.Topology.Category.DeltaGenerated.Quillen.FibreLoops

universe u

namespace DeltaGeneratedQuillen

open CategoryTheory HomotopicalAlgebra Topology unitInterval MorphismProperty
open DeltaGenerated

/-- Fillers for every square from `∂Iⁿ → Iⁿ` give the right lifting property against `I`. -/
theorem igen_rlp_of_hasCubeLifts {X Y : DeltaGenerated.{u}} (p : X ⟶ Y)
    (h : HasCubeLifts p.hom.hom) : Igen.{u}.rlp p := by
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {t b} sq => ?_⟩
  have hw := congrArg (homEquiv (Cube.boundary (Fin n)) _) sq.w
  rw [homEquiv_comp, homEquiv_bdryIncl_comp] at hw
  obtain ⟨L, hL, hpL⟩ := h n (homEquiv _ _ t) (homEquiv _ _ b)
    (fun c => (DFunLike.congr_fun hw c).symm)
  refine ⟨⟨{ l := (homEquiv _ _).symm L, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply (homEquiv _ _).injective
    rw [homEquiv_bdryIncl_comp, Equiv.apply_symm_apply]
    exact ContinuousMap.ext hL
  · apply (homEquiv _ _).injective
    rw [homEquiv_comp, Equiv.apply_symm_apply]
    exact hpL

/-- The `I`-injectives are the maps with fillers for every square from `∂Iⁿ → Iⁿ`. -/
theorem igen_rlp_iff_hasCubeLifts {X Y : DeltaGenerated.{u}} (p : X ⟶ Y) :
    Igen.{u}.rlp p ↔ HasCubeLifts p.hom.hom :=
  ⟨fun hp n f F h => exists_lift_rel_boundary hp n f F h, igen_rlp_of_hasCubeLifts p⟩

/-- H2, half `⊇`, in the compression form: every weak homotopy equivalence that is a
Serre fibration has the compression property in every dimension. -/
def H2_sup_compression : Prop :=
  ∀ ⦃X Y : DeltaGenerated.{u}⦄ (p : X ⟶ Y), weakHomotopyEquivalences p → serreFibrations p →
    IsCompressing p.hom.hom

/-- The half `⊇` of H2 from compression (the open box corrects the homotopy). -/
theorem h2_sup_of_compression (h : H2_sup_compression.{u}) : H2_sup.{u} := by
  rintro X Y p ⟨hw, hs⟩
  exact igen_rlp_of_hasCubeLifts p
    (hasCubeLifts_of_isCompressing ((serreFibrations_iff p).1 hs) (h p hw hs))

/-- Compression from the half `⊇` of H2: the two propositions are equivalent. -/
theorem compression_of_h2_sup (h : H2_sup.{u}) : H2_sup_compression.{u} := fun _ _ p hw hs =>
  isCompressing_of_hasCubeLifts ((igen_rlp_iff_hasCubeLifts p).1 (h p ⟨hw, hs⟩))

/-- The header's `H2_rlp_I` from compression. -/
theorem h2_of_compression (h : H2_sup_compression.{u}) : H2_rlp_I.{u} :=
  h2_of_sup (h2_sup_of_compression h)

/-- Dimension `0` of compression is proved: a weak homotopy equivalence is onto on `π₀`. -/
theorem isCompressingAt_zero_of_weq {X Y : DeltaGenerated.{u}} {p : X ⟶ Y}
    (hw : weakHomotopyEquivalences p) : IsCompressingAt p.hom.hom 0 :=
  isCompressingAt_zero ((weakHomotopyEquivalences_iff p).1 hw).1.2

/-- H2, half `⊇`, proved: a weak homotopy equivalence that is a Serre fibration has weakly
contractible fibres, so it fills every square from `∂Iⁿ → Iⁿ`. -/
theorem h2_sup : H2_sup.{u} := by
  rintro X Y p ⟨hw, hs⟩
  obtain ⟨h0, hn⟩ := (weakHomotopyEquivalences_iff p).1 hw
  exact igen_rlp_of_hasCubeLifts p
    (hasCubeLifts_of_bijective ((serreFibrations_iff p).1 hs) h0.2 hn)

/-- The compression property, proved (from `h2_sup`). -/
theorem h2_sup_compression : H2_sup_compression.{u} :=
  compression_of_h2_sup h2_sup

/-- H2, proved: the `I`-injectives are the trivial fibrations. -/
theorem h2 : H2_rlp_I.{u} :=
  h2_of_sup h2_sup

end DeltaGeneratedQuillen
