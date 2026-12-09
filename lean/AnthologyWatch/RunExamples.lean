import AnthologyWatch.RunSpec
import AnthologyWatch.Witnesses

namespace AnthologyWatch.Examples

def z : Name := 8

def world (t : Table) (out : Nat → Nat := fun _ => 0) : World := ⟨noLocate t, out⟩

def report (ps : List Path) : Batch := ⟨ps, []⟩

def topNote : Table := [([a], file 10 1 1)]

def shortLink : List Moment :=
  [.change (.link [a] [z] 2) none (report [[z], []]),
   .change (.remove [z] 3) none (report [[z]]),
   .handle (report [[z], []])]

def inFolder : Table := [([d], dir 20), ([d, a], file 10 1 1)]

def outsideLink : Nat → Nat := fun i => if i = 10 then 1 else 0

def renamedDuringBatch : List Moment :=
  [.change (.link [d, a] [z] 2) none (report [[z], [d]]),
   .change (.move [z] [c] 3) none (report [[z], [c]]),
   .handle (report [[z], [d]]),
   .change (.chmod [c] 4) none (report [[c]]),
   .change (.moveOut [c] 5) none (report [[c]]),
   .handle (report [[z], [c]])]

def renamedOneBatch : List Moment :=
  [.change (.link [d, a] [z] 2) none (report [[z], [d]]),
   .change (.move [z] [c] 3) none (report [[z], [c]]),
   .change (.chmod [c] 4) none (report [[c]]),
   .change (.moveOut [c] 5) none (report [[c]]),
   .handle (report [[z], [d], [c]])]

def backupLinkedIn : List Moment :=
  [.change (.linkIn [z] (file 10 1) 2) none (report [[z]]),
   .change (.remove [z] 3) none (report [[z]]),
   .handle (report [[z]])]

def unseenRun (k : Nat) : List Moment := [.change (.unseen 10 1 k) none (report [])]

def flippedLinkBefore : Table := [([a], file 10 1 2), ([d], dir 20), ([d, a], file 11 1 2), ([d, z], file 11 1 2)]

def renameOverAFlippedLink : List Moment :=
  [.change (.flip [d, z] 3) none (report [[d, z]]), .own (.renamed [a] [d, z]) (fun _ => 4) none (report [[a], [d, z]]),
    .handle (report [[a], [d, z]])]

def unseenThenBatch : List Moment :=
  [.change (.unseen 10 1 2) none (report []), .change (.create [b] (file 11 1)) none (report [[b]]),
    .handle (report [[b]])]

def finalTable (S : Settler) (d0 : World) (ms : List Moment) : Table :=
  (runWith S record (S ⟨[], []⟩ d0 wholeVault, d0) ms).1.table

def finalDisk (S : Settler) (d0 : World) (ms : List Moment) : Table :=
  view (runWith S record (S ⟨[], []⟩ d0 wholeVault, d0) ms).2.fs.entries

def sameRows (x y : Table) : Bool :=
  x.all (fun e => find y e.1 == some e.2) && y.all (fun e => find x e.1 == some e.2)

def current : Settler := settleWith { rootRescans := false, doubtsLinks := false }
def noRootRescan : Settler := settleWith { rootRescans := false }
def noDoubt : Settler := settleWith { doubtsLinks := false }

def stamps (n : Nat) : Nat → Nat := fun _ => n

def knownA : Table := [([a], file 10 1)]
def editedA : Table := [([a], file 10 9 2)]

def evictedA : Table := [([a], file 10 1 2)]
def renameA : Own := .renamed [a] [b]

def linkPair : Table := [([a], file 10 1), ([b], file 10 1)]
def writeA : Own := .wrote [a] (file 10 2)

def twoFiles : Table := [([a], file 10 1), ([b], file 11 1)]
def twoFilesTouched : Table := [([a], file 10 2 2), ([b], file 11 1 5)]

def twice : List (Path × Meta) := [([a], file 10 2), ([a], file 11 3)]
def oneFolder : List (Path × Meta) := [([d, a], file 10 1), ([d, b], file 11 1)]
def otherFolder : Table := [([a], file 10 1), ([d], dir 20), ([d, b], file 10 1)]
def apartFolder : Table := [([a], file 10 1), ([d], dir 20), ([d, b], file 12 1)]
def intoFolder : List (Path × Meta) := [([a], file 11 2)]

def goneRun : List Moment :=
  [.change (.remove [a] 2) none (report [[a]]), .own renameA (stamps 5) none (report []),
   .handle (report [[a]])]

def sameInodeRun : List Moment := [.own renameA (stamps 5) none (report [])]

def ownWriteRun : List Moment :=
  [.own writeA (stamps 3) none (report [[a], [b]]), .handle (report [[a], [b]])]

def ownRenameRun : List Moment :=
  [.change (.write 10 true 9) none (report [[a]]), .own renameA (stamps 5) none (report [[a], [b]]),
   .handle (report [[a], [b]])]

def nestedBefore : Table := [([d], dir 20), ([d, x], dir 21), ([d, x, a], file 10 1), ([a], file 10 1)]

def nestedRun : List Moment := [.change (.move [d] [e] 2) none (report [[d], [e]]), .handle (report [[d], [e]])]

def ownNestedRun : List Moment :=
  [.own (.renamed [d] [e]) (stamps 2) none (report [[d], [e]]),
   .change (.chmod [e, x, a] 3) none (report [[e, x, a]]),
   .handle (report [[d], [e], [e, x, a]])]

def displacedRun : List Moment :=
  [.change (.move [d, x, a] [d, z] 2) none (report [[d, x, a], [d, z]]),
   .own (.wrote [d, x, a] (file 100 3)) (stamps 3) none (report [[d, x, a]]),
   .handle (report [[d, x, a]]),
   .own (.renamed [d, x, a] [d, z]) (stamps 4) none (report [[d, x, a], [d, z]]),
   .handle (report [[d, x, a], [d, z]])]

def folderBefore : Table := [([d], dir 20), ([d, a], file 10 1)]

def folderRun : List Moment :=
  [.change (.create [d, b] (file 11 1)) none (report [[d, b]]), .handle (report [[d, b]])]

end AnthologyWatch.Examples
