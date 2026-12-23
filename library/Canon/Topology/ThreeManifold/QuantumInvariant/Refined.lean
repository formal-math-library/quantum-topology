import Canon.Topology.ThreeManifold.ReshetikhinTuraev.Basic

/-!
# The Rokhlin invariant from an even linking matrix

A framed link all of whose framings are even presents a spin manifold bounding its trace, a spin
four-manifold whose intersection form is the linking matrix.
-/

/-- The class modulo `16` of the signature of an even linking matrix: the Rokhlin invariant of
the manifold presented by surgery on the framed link, with the spin structure extending over the
trace of the surgery. -/
noncomputable def FramedLink.rokhlinInvariant {n : Type*} [Fintype n] [DecidableEq n]
    (Λ : {Λ : Matrix n n ℤ // Λ.IsSymm ∧ ∀ k, Even (Λ k k)}) : ZMod 16 :=
  (Λ.1.intSignature : ZMod 16)
