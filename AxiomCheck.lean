import GraffitiLean
#print axioms Graffiti.wow195
#print axioms Graffiti.wow195_excl
#print axioms Graffiti.hsf
#check @Graffiti.wow195
#check @Graffiti.wow195_excl
-- the ASCII form of the statement printed in the paper has exactly the type of `wow195`
example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (_hconn : G.Connected)
    (hDE : Finset.univ.sum (Graffiti.oddCount G) <= Finset.univ.sum (Graffiti.evenCount G))
    (i : V) : Graffiti.eig G i <= ((Finset.univ.sup (Graffiti.evenCount G) : Nat) : Real) :=
  Graffiti.wow195 G _hconn hDE i
