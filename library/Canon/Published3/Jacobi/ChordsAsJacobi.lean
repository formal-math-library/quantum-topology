/-
Chord diagrams on strands as Jacobi diagrams.
-/
import Canon.Lemmas.Jacobi.StrandResolution.Algebra

/-!
# Chord diagrams on strands as Jacobi diagrams

A chord diagram on strands is a Jacobi diagram without trivalent vertices.  The four-term relations
follow from the relation `S = T - U`, so this is a homomorphism of algebras.

## Main definitions

* `Published3.chordsAsJacobi R X`: the homomorphism that reads a chord diagram on the strands `X` as
  a Jacobi diagram.
-/

namespace Published3

open Jacobi StrandChord FiniteTypeFoundations StrandResolution

/-- The Jacobi diagram of a chord diagram: the legs are the end points of the chords, an edge joins
the two ends of every chord, and the legs on a strand are met from the highest to the lowest. -/
noncomputable def fallingTangle {X : Type} [DecidableEq X] (D : StrandChord.Diagram X) :
    TangleDiagram X :=
  pairingFamily partner (partner_involutive D.isValid_chords) (partner_ne D.isValid_chords)
    (fun x => (sortByHeight (fun z : {z // z ∈ Raw.points D.chords} => z.1) x).reverse)
    (fun x => List.nodup_reverse.2 (nodup_sortByHeight _ x))
    (fun x y h => by simpa using sortByHeight_disjoint _ h)
    (fun l => by simpa using exists_mem_sortByHeight _ l)

variable (R : Type*) [CommRing R] (X : Type) [Fintype X] [DecidableEq X]

variable {X} in
/-- Reading a chord diagram downwards is reading it upwards after all strands have been turned. -/
theorem of_fallingTangle (D : StrandChord.Diagram X) :
    TangleSpace.of R (fun _ : X => SiteKind.interval) (fallingTangle D) =
      downAlgEquiv R X (ChordAlgebra.of R X D) := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ z ∈ Raw.points D.chords, z.2 < M :=
    ⟨(Raw.points D.chords).sup Prod.snd + 1, fun z hz =>
      Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hz)⟩
  have hinj : Set.InjOn (fun z : X × ℕ => (z.1, M - z.2)) (Raw.points D.chords) := by
    intro z hz w hw h
    have h1 := hM z hz
    have h2 := hM w hw
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj h
    exact Prod.ext e₁ (by omega)
  have hglue : D.glue (fun x : X => (x, 0)) (fun _ => true) =
      StrandChord.Diagram.ofRaw (D.chords.image (Sym2.map fun z => (z.1, M - z.2))) := by
    conv_lhs => rw [← D.ofRaw_chords]
    refine StrandChord.Diagram.glue_ofRaw D.isValid_chords piece_injective _ (fun _ _ => rfl)
      (fun _ _ _ _ _ h => absurd h (lt_irrefl 0)) fun z hz w hw _ h => ?_
    have h1 := hM z hz
    have h2 := hM w hw
    simp only [if_true]
    omega
  set key : {z // z ∈ Raw.points D.chords} → X × ℕ := fun z => (z.1.1, M - z.1.2) with hkey
  have hkey' : Function.Injective key := fun z w h => Subtype.ext (hinj z.2 w.2 h)
  have hlist : (fun x => (sortByHeight (fun z : {z // z ∈ Raw.points D.chords} => z.1) x).reverse) =
      sortByHeight key := by
    funext x
    refine eq_of_increasing (key := key) ?_ (pairwise_sortByHeight hkey' x) fun a => ?_
    · rw [List.pairwise_reverse]
      refine (pairwise_sortByHeight Subtype.val_injective x).imp fun {a b} h => ?_
      have h1 := hM a.1 a.2
      have h2 := hM b.1 b.2
      simp only [hkey]
      omega
    · rw [List.mem_reverse, mem_sortByHeight, mem_sortByHeight]
  have hfall : fallingTangle D = placedTangle key partner (partner_involutive D.isValid_chords)
      (partner_ne D.isValid_chords) :=
    pairingFamily_congr _ _ hlist _ _ _ _ _ _
  change _ = downEquiv R X (ChordAlgebra.of R X D)
  rw [downEquiv_apply, turnAll_of, hglue, chordsToJacobi_of, hfall]
  refine (TangleSpace.of_iso (chordTangle_ofRaw_iso _ _ hkey' (D.isValid_chords.image hinj)
    (fun a => Finset.mem_image_of_mem _ (mk_partner_mem a)) (fun z hz => ?_) _)).symm
  rw [Raw.points_image] at hz
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
  exact ⟨⟨w, hw⟩, rfl⟩

/-- The multiplicative map that sends a chord diagram to the class of its Jacobi diagram. -/
noncomputable def fallingClass :
    StrandChord.Diagram X →* TangleSpace R fun _ : X => SiteKind.interval where
  toFun D := TangleSpace.of R _ (fallingTangle D)
  map_one' := by rw [of_fallingTangle, map_one, map_one]
  map_mul' D E := by simp only [of_fallingTangle, map_mul]

/-- The linear extension of `fallingClass` factors through the four-term relations. -/
theorem lift_fallingClass (x : MonoidAlgebra R (StrandChord.Diagram X)) :
    MonoidAlgebra.lift R (TangleSpace R fun _ : X => SiteKind.interval) (StrandChord.Diagram X)
      (fallingClass R X) x = downAlgEquiv R X (ChordAlgebra.mk R X x) := by
  have h : MonoidAlgebra.lift R (TangleSpace R fun _ : X => SiteKind.interval)
      (StrandChord.Diagram X) (fallingClass R X) =
      (downAlgEquiv R X).toAlgHom.comp (ChordAlgebra.mk R X) := by
    ext D
    have hD : fallingClass R X D = _ := of_fallingTangle R D
    simpa [ChordAlgebra.of] using hD
  exact DFunLike.congr_fun h x

/-- The homomorphism of algebras that reads a chord diagram on the strands `X` as a Jacobi diagram
without trivalent vertices.  In both algebras the first factor of a product stands on top of the
second one, and here the strands run downwards.

See more: cdm-vassiliev-book p.155
See more: bar-natan-vassiliev-invariants p.15
Convention: the first leg on a strand is the highest end point of a chord on it. -/
noncomputable def chordsAsJacobi :
    ChordAlgebra R X →ₐ[R] TangleSpace R fun _ : X => SiteKind.interval :=
  ChordAlgebra.lift R X (fallingClass R X) fun x y h => by
    rw [lift_fallingClass, lift_fallingClass]
    exact congrArg _ (RingQuot.mkAlgHom_rel R h)

end Published3
