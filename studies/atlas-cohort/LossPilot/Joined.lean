import LossPilot.Block16384
import LossPilot.Block32768
import LossPilot.Block49152
import LossPilot.Block65536
import LossPilot.Block81920
import LossPilot.Block98304
import LossPilot.Block114688
import LossPilot.Block131072
import LossPilot.Block147456
import LossPilot.Block163840
import LossPilot.Block180224
import LossPilot.Block196608
import LossPilot.Block212992
import LossPilot.Block229376
import LossPilot.Block245760
import LossPilot.Block262144
import LossPilot.Block278528
import LossPilot.Block294912
import LossPilot.Block311296
import LossPilot.Block327680
import LossPilot.Block344064
import LossPilot.Block360448
import LossPilot.Block376832
import LossPilot.Block393216
import LossPilot.Block409600
import LossPilot.Block425984
import LossPilot.Block442368
import LossPilot.Block458752
import LossPilot.Block475136
import LossPilot.Block491520
import LossPilot.Block507904
import LossPilot.Block524288
import LossPilot.Block540672
import LossPilot.Block557056
import LossPilot.Block573440
import LossPilot.Block589824
import LossPilot.Block606208
import LossPilot.Block622592
import LossPilot.Block638976
import LossPilot.Block655360
import LossPilot.Block671744
import LossPilot.Block688128
import LossPilot.Block704512
import LossPilot.Block720896
import LossPilot.Block737280
import LossPilot.Block753664
import LossPilot.Block770048
import LossPilot.Block786432
import LossPilot.Block802816
import LossPilot.Block819200
import LossPilot.Block835584
import LossPilot.Block851968
import LossPilot.Block868352
import LossPilot.Block884736
import LossPilot.Block901120
import LossPilot.Block917504
import LossPilot.Block933888
import LossPilot.Block950272
import LossPilot.Block966656
import LossPilot.Block983040
import LossPilot.Block999424
import LossPilot.Block1015808
import LossPilot.Block1032192
import LossPilot.Block1048576
namespace AtlasFrontier.LastFailure.Lost260.Pilot
open TurmiteInterop TurmiteInterop.SparseReplay
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
set_option Elab.async false
theorem replay : Segment grid (ant band) initial at1048576 1048576 :=
  (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append block16384 block32768) (Segment.append block49152 block65536)) (Segment.append (Segment.append block81920 block98304) (Segment.append block114688 block131072))) (Segment.append (Segment.append (Segment.append block147456 block163840) (Segment.append block180224 block196608)) (Segment.append (Segment.append block212992 block229376) (Segment.append block245760 block262144)))) (Segment.append (Segment.append (Segment.append (Segment.append block278528 block294912) (Segment.append block311296 block327680)) (Segment.append (Segment.append block344064 block360448) (Segment.append block376832 block393216))) (Segment.append (Segment.append (Segment.append block409600 block425984) (Segment.append block442368 block458752)) (Segment.append (Segment.append block475136 block491520) (Segment.append block507904 block524288))))) (Segment.append (Segment.append (Segment.append (Segment.append (Segment.append block540672 block557056) (Segment.append block573440 block589824)) (Segment.append (Segment.append block606208 block622592) (Segment.append block638976 block655360))) (Segment.append (Segment.append (Segment.append block671744 block688128) (Segment.append block704512 block720896)) (Segment.append (Segment.append block737280 block753664) (Segment.append block770048 block786432)))) (Segment.append (Segment.append (Segment.append (Segment.append block802816 block819200) (Segment.append block835584 block851968)) (Segment.append (Segment.append block868352 block884736) (Segment.append block901120 block917504))) (Segment.append (Segment.append (Segment.append block933888 block950272) (Segment.append block966656 block983040)) (Segment.append (Segment.append block999424 block1015808) (Segment.append block1032192 block1048576))))))
end AtlasFrontier.LastFailure.Lost260.Pilot
