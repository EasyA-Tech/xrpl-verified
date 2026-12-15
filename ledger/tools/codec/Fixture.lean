import Measured
open XRPL XRPL.Footprint XRPL.Measured XRPL.PaymentPacket
#eval fixtureBytes
#eval signingBytes fixture
#eval (Footprint.raw 0 0 [src,dst]).map Fin.val
#eval (Footprint.raw 0 145 [replacement]).map Fin.val
